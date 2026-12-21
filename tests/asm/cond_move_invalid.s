  # Opcode 10111 has no "always" form: condition code 0 is an invalid
  # instruction, which stops this emulator.
  .text
  .global _start
_start:
  .fill 0xB8000043 # condition 0, cmov r2, r3
  mov  r2 r0
  movi r1 0
  trap
