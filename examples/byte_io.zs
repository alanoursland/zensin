// The host may transfer fewer bytes than requested. Only echo the bytes read.
mem packet[256]: u8

ext fn receive(dst: mut_bytes(n), n: u64) -> (got: u64) where (got <= n)
ext fn transmit(src: bytes(n), n: u64) -> (sent: u64) where (sent <= n)

fn echo(off: u64, count: u64) -> (sent: u64)
where (off < 256, count <= 256 - off, sent <= count) {
    let got = receive(#packet[off], count)
    let wrote = transmit(#packet[off], got)
    return wrote
}

fn put_byte(i: u64, value: u64) -> u64
where (i < 256, value < 256) {
    packet[i] = value
    return packet[i]
}
