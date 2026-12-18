CC = gcc-13
CFLAGS = -std=c17 -O3 -march=native -flto -funroll-loops -fomit-frame-pointer -fopenmp -Wall -Wextra -Wpedantic -Wshadow -Wconversion -Wdouble-promotion -Wformat=2
LDLIBS = -lcrypto -lm

a006622: a006622.c Makefile
	$(CC) $(CFLAGS) $< -o $@ $(LDLIBS)

.PHONY: check
check: a006622
	./a006622 check
