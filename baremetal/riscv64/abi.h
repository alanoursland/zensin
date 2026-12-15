/* Shared by the two position-independent U-mode programs and the S-mode test. */
#define USER_TEXT   0x40000000
#define A_DATA      0x40001000
#define B_DATA      0x40002000
#define RECV        0
#define SEND        1
#define B_RECV      0
#define A_SEND      1
#define A_RECV      2
#define B_SEND      3
#define REQUEST     0x1357
#define BADGE_A     0xa1
#define BADGE_B     0xb2
