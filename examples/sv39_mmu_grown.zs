const SV39_MODE_VAL: u64 = 8

pred PageAligned4K(pa: u64) {
    pa != 0 && pa & 0xFFF == 0 && pa >> 56 == 0
}

pred SatpCsr_ppn_Fits(val: u64) {
    val <= 0xfffffffffff
}

fn SatpCsr_get_ppn(word: u64) -> (val: SatpCsr_ppn_Fits) {
    let extracted = word & 0xfffffffffff
    return extracted
}

fn SatpCsr_set_ppn(word: u64, val: SatpCsr_ppn_Fits) -> (updated: u64) {
    let cleared = word & 0xfffff00000000000
    let merged = cleared | val
    return merged
}

pred SatpCsr_asid_Fits(val: u64) {
    val <= 0xffff
}

fn SatpCsr_get_asid(word: u64) -> (val: SatpCsr_asid_Fits) {
    let extracted = word >> 44 & 0xffff
    return extracted
}

fn SatpCsr_set_asid(word: u64, val: SatpCsr_asid_Fits) -> (updated: u64) {
    let cleared = word & 0xf0000fffffffffff
    let merged = cleared | val << 44
    return merged
}

pred SatpCsr_mode_Fits(val: u64) {
    val <= 0xf
}

fn SatpCsr_get_mode(word: u64) -> (val: SatpCsr_mode_Fits) {
    let extracted = word >> 60 & 0xf
    return extracted
}

fn SatpCsr_set_mode(word: u64, val: SatpCsr_mode_Fits) -> (updated: u64) {
    let cleared = word & 0xfffffffffffffff
    let merged = cleared | val << 60
    return merged
}

pred Sv39Leaf_valid_Fits(val: u64) {
    val <= 0x1
}

fn Sv39Leaf_get_valid(word: u64) -> (val: Sv39Leaf_valid_Fits) {
    let extracted = word & 0x1
    return extracted
}

fn Sv39Leaf_set_valid(word: u64, val: Sv39Leaf_valid_Fits) -> (updated: u64) {
    let cleared = word & 0xfffffffffffffffe
    let merged = cleared | val
    return merged
}

pred Sv39Leaf_read_Fits(val: u64) {
    val <= 0x1
}

fn Sv39Leaf_get_read(word: u64) -> (val: Sv39Leaf_read_Fits) {
    let extracted = word >> 1 & 0x1
    return extracted
}

fn Sv39Leaf_set_read(word: u64, val: Sv39Leaf_read_Fits) -> (updated: u64) {
    let cleared = word & 0xfffffffffffffffd
    let merged = cleared | val << 1
    return merged
}

pred Sv39Leaf_write_Fits(val: u64) {
    val <= 0x1
}

fn Sv39Leaf_get_write(word: u64) -> (val: Sv39Leaf_write_Fits) {
    let extracted = word >> 2 & 0x1
    return extracted
}

fn Sv39Leaf_set_write(word: u64, val: Sv39Leaf_write_Fits) -> (updated: u64) {
    let cleared = word & 0xfffffffffffffffb
    let merged = cleared | val << 2
    return merged
}

pred Sv39Leaf_exec_Fits(val: u64) {
    val <= 0x1
}

fn Sv39Leaf_get_exec(word: u64) -> (val: Sv39Leaf_exec_Fits) {
    let extracted = word >> 3 & 0x1
    return extracted
}

fn Sv39Leaf_set_exec(word: u64, val: Sv39Leaf_exec_Fits) -> (updated: u64) {
    let cleared = word & 0xfffffffffffffff7
    let merged = cleared | val << 3
    return merged
}

pred Sv39Leaf_user_Fits(val: u64) {
    val <= 0x1
}

fn Sv39Leaf_get_user(word: u64) -> (val: Sv39Leaf_user_Fits) {
    let extracted = word >> 4 & 0x1
    return extracted
}

fn Sv39Leaf_set_user(word: u64, val: Sv39Leaf_user_Fits) -> (updated: u64) {
    let cleared = word & 0xffffffffffffffef
    let merged = cleared | val << 4
    return merged
}

pred Sv39Leaf_global_Fits(val: u64) {
    val <= 0x1
}

fn Sv39Leaf_get_global(word: u64) -> (val: Sv39Leaf_global_Fits) {
    let extracted = word >> 5 & 0x1
    return extracted
}

fn Sv39Leaf_set_global(word: u64, val: Sv39Leaf_global_Fits) -> (updated: u64) {
    let cleared = word & 0xffffffffffffffdf
    let merged = cleared | val << 5
    return merged
}

pred Sv39Leaf_accessed_Fits(val: u64) {
    val <= 0x1
}

fn Sv39Leaf_get_accessed(word: u64) -> (val: Sv39Leaf_accessed_Fits) {
    let extracted = word >> 6 & 0x1
    return extracted
}

fn Sv39Leaf_set_accessed(word: u64, val: Sv39Leaf_accessed_Fits) -> (updated: u64) {
    let cleared = word & 0xffffffffffffffbf
    let merged = cleared | val << 6
    return merged
}

pred Sv39Leaf_dirty_Fits(val: u64) {
    val <= 0x1
}

fn Sv39Leaf_get_dirty(word: u64) -> (val: Sv39Leaf_dirty_Fits) {
    let extracted = word >> 7 & 0x1
    return extracted
}

fn Sv39Leaf_set_dirty(word: u64, val: Sv39Leaf_dirty_Fits) -> (updated: u64) {
    let cleared = word & 0xffffffffffffff7f
    let merged = cleared | val << 7
    return merged
}

pred Sv39Leaf_ppn_Fits(val: u64) {
    val <= 0xfffffffffff
}

fn Sv39Leaf_get_ppn(word: u64) -> (val: Sv39Leaf_ppn_Fits) {
    let extracted = word >> 10 & 0xfffffffffff
    return extracted
}

fn Sv39Leaf_set_ppn(word: u64, val: Sv39Leaf_ppn_Fits) -> (updated: u64) {
    let cleared = word & 0xffc00000000003ff
    let merged = cleared | val << 10
    return merged
}

const AsidTable_CAP: u64 = 16

const AsidTable_STRIDE: u64 = 4

mem AsidTable_mem[64]

pred AsidTable_Row(row: u64) {
    row < 16
}

fn AsidTable_get_active(row: AsidTable_Row) -> (val: u64) {
    let slot = row * 4
    must(slot < 64)
    return AsidTable_mem[slot]
}

fn AsidTable_set_active(row: AsidTable_Row, val: u64) {
    let slot = row * 4
    must(slot < 64)
    AsidTable_mem[slot] = val
}

fn AsidTable_ref_active(row: AsidTable_Row) -> (ptr: u64#) {
    let slot = row * 4
    must(slot < 64)
    return #AsidTable_mem[slot]
}

fn AsidTable_get_root_pt_pa(row: AsidTable_Row) -> (val: u64) {
    let slot = row * 4 + 1
    must(slot < 64)
    return AsidTable_mem[slot]
}

fn AsidTable_set_root_pt_pa(row: AsidTable_Row, val: PageAligned4K) {
    let slot = row * 4 + 1
    must(slot < 64)
    AsidTable_mem[slot] = val
}

fn AsidTable_get_satp_cached(row: AsidTable_Row) -> (val: u64) {
    let slot = row * 4 + 2
    must(slot < 64)
    return AsidTable_mem[slot]
}

fn AsidTable_set_satp_cached(row: AsidTable_Row, val: u64) {
    let slot = row * 4 + 2
    must(slot < 64)
    AsidTable_mem[slot] = val
}

fn AsidTable_ref_satp_cached(row: AsidTable_Row) -> (ptr: u64#) {
    let slot = row * 4 + 2
    must(slot < 64)
    return #AsidTable_mem[slot]
}

fn AsidTable_get_tlb_flushes(row: AsidTable_Row) -> (val: u64) {
    let slot = row * 4 + 3
    must(slot < 64)
    return AsidTable_mem[slot]
}

fn AsidTable_set_tlb_flushes(row: AsidTable_Row, val: u64) {
    let slot = row * 4 + 3
    must(slot < 64)
    AsidTable_mem[slot] = val
}

fn AsidTable_ref_tlb_flushes(row: AsidTable_Row) -> (ptr: u64#) {
    let slot = row * 4 + 3
    must(slot < 64)
    return #AsidTable_mem[slot]
}

fn register_address_space(slot: AsidTable_Row, root_pa: PageAligned4K) -> (satp_val: u64) {
    let root_ppn = root_pa >> 12
    must(root_ppn: SatpCsr_ppn_Fits)
    must(slot: SatpCsr_asid_Fits)
    let satp0 = SatpCsr_set_ppn(0, root_ppn)
    let satp1 = SatpCsr_set_asid(satp0, slot)
    let satp_final = SatpCsr_set_mode(satp1, SV39_MODE_VAL)
    AsidTable_set_active(slot, 1)
    AsidTable_set_root_pt_pa(slot, root_pa)
    AsidTable_set_satp_cached(slot, satp_final)
    return satp_final
}

fn record_tlb_shootdown(slot: AsidTable_Row) -> (new_count: u64) {
    let cnt_ptr: u64# = AsidTable_ref_tlb_flushes(slot)
    @cnt_ptr = @cnt_ptr + 1
    return @cnt_ptr
}
