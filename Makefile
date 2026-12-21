# Build every program and run the rigorous verification.
#   make            build all C programs
#   make verify     re-run the interval verification for m = 1..112 (about 2 minutes) and compare with verify_iv_m1_112.txt
#   make controls   the three runs that are expected to FAIL (see README)
#   make clean      remove the binaries
# On macOS, use: make ARCH=-mcpu=native

CC     ?= cc
ARCH   ?= -march=native
CFLAGS ?= -O3 $(ARCH)
PYTHON ?= python3

PLAIN = tworise brute_r b3nm b3idx bridx b4tab
GMP   = brise b3fast
PROGS = $(PLAIN) $(GMP) b4check

all: $(PROGS)

$(PLAIN): %: %.c
	$(CC) $(CFLAGS) -o $@ $<

$(GMP): %: %.c
	$(CC) $(CFLAGS) -o $@ $< -lgmp

b4check: b4check.c
	$(CC) $(CFLAGS) -pthread -o $@ $<

verify:
	$(PYTHON) verify_iv.py 1 112 2=grid_dense.txt 3=grid3.txt 4=grid4.txt > verify_iv_m1_112.new
	@# verify_iv_m1_112.txt predates the "(K=...)" annotation that verify_iv.py now prints; ignore that field
	sed 's/ (K=[^)]*)//' verify_iv_m1_112.new | diff verify_iv_m1_112.txt - \
	  && echo "verify: ALL PROVED, output matches verify_iv_m1_112.txt"

controls:
	-$(PYTHON) verify_iv.py 102 102 2=grid_dense.txt
	-$(PYTHON) verify_iv.py 110 112 2=grid_dense.txt 3=grid3.txt
	-$(PYTHON) verify_iv.py 113 113 2=grid_dense.txt 3=grid3.txt 4=grid4.txt

checksums:
	sha256sum -c sha256sums.txt

clean:
	rm -f $(PROGS) *.new

.PHONY: all verify controls checksums clean
