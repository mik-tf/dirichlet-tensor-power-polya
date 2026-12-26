PYTHON ?= python3
MDTEXPDF ?= mdtexpdf
PAPER_PDF := dirichlet-tensor-power-polya.pdf

.PHONY: all check figures pdf lean sums verify-sums clean

all: check figures pdf

# The three check scripts are independent; "make -j3 check" runs them together.
check: results/check_measures.txt results/check_constants.txt results/check_spectral.txt

results/check_%.txt: code/check_%.py code/common.py
	@mkdir -p results
	$(PYTHON) -B $< > $@
	@tail -n 1 $@

figures:
	$(PYTHON) -B code/make_figures.py

pdf: $(PAPER_PDF) intro/intro.pdf

$(PAPER_PDF): paper.md $(wildcard figures/*.png)
	$(MDTEXPDF) convert --read-metadata $< $@

intro/intro.pdf: intro/intro.md $(wildcard figures/*.png)
	cd intro && $(MDTEXPDF) convert --read-metadata intro.md intro.pdf

# Needs elan. Fetches the Mathlib cache, then builds the project.
lean:
	cd lean && lake exe cache get && lake build

sums:
	find README.md paper.md $(PAPER_PDF) intro code figures lean/TensorPolya lean/TensorPolya.lean lean/lakefile.lean lean/lean-toolchain lean/lake-manifest.json results -maxdepth 2 -type f ! -name SHA256SUMS ! -name '*.pyc' | LC_ALL=C sort | xargs sha256sum > results/SHA256SUMS

verify-sums:
	sha256sum -c --quiet results/SHA256SUMS

clean:
	rm -f $(PAPER_PDF) intro/intro.pdf
