#![no_std]
use core::slice;

#[no_mangle]
pub unsafe extern "C" fn adler2_compute_slice(ptr: *const u8, len: usize) -> u32 {
    if ptr.is_null() || len == 0 {
        return 1;
    }
    let data = slice::from_raw_parts(ptr, len);
    adler2::adler32_slice(data)
}

#[panic_handler]
fn panic(_info: &core::panic::PanicInfo) -> ! {
    loop {}
}
