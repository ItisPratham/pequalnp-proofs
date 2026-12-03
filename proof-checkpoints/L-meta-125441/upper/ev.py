# quick formula evaluator: wires r0..r5 = 0..5, c0..c5 = 6..11; masks over 36 samples (bit 6i+j)
T=15088035712; M=(1<<36)-1
r=[sum(1<<(6*i+j) for j in range(6)) for i in range(6)]
c=[sum(1<<(6*i+j) for i in range(6)) for j in range(6)]
def OR(*a):
    x=0
    for y in a: x|=y
    return x
def show(x): print('\n'.join(''.join('1' if x>>(6*i+j)&1 else '.' for j in range(6)) for i in range(6)))
