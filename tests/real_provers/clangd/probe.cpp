namespace arithmetic {
constexpr int increment() { return ROSETTA_STEP; }
int step(int n) { return n + increment(); }
}
int example() { /* Ω😀 */ return arithmetic::step(1); }
