import Kernel.Proofs.PrepPciReadbacks

namespace Kernel.Proofs.Direct.PrepPci
open X86.Machine X86Proofs Kernel.Spec.World Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem call20b4fd : CallCode 0x20b4fd 0x2074d5 := by decide +kernel
theorem call20b509 : CallCode 0x20b509 0x2074d5 := by decide +kernel
theorem call20b5a1 : CallCode 0x20b5a1 0x2074d5 := by decide +kernel
theorem call20b5ad : CallCode 0x20b5ad 0x2074d5 := by decide +kernel

def AtProgram (saved : Addr) (i : Nat) (x : View) : Prop :=
  x.regs[14] = bump (i*4) ∧ x.regs[15] = saved

variable {g : Setup} {x : View} {a v : UInt32} {i : Nat} {bars next : List UInt32}
variable {pc outPC endPC saved : Addr}

variable [Kernel.Proofs.NetworkConfig]

theorem program_calls (addrCall : CallCode pc 0x2074d5) (dataCall : CallCode outPC 0x2074d5)
    (hi : i < 6) (ip : x.pc = pc) (sp : x.sp = 0x123fec0) (back : Low x.ram)
    (di : x.regs[7] = 0xcf8) (si : x.regs[6] = (barAddr i).toBitVec.setWidth 64)
    (bx : x.regs[3] = v.toBitVec.setWidth 64) (inv : AtProgram saved i x)
    (data : ∀ {z : View}, z.pc = pc+5 → z.regs[3] = v.toBitVec.setWidth 64 →
      PrepCert.Cert g.w g.l 2 z (fun t => t.pc = outPC ∧ t.regs[7] = 0xcfc ∧
        t.regs[6] = v.toBitVec.setWidth 64 ∧ t.sp = z.sp ∧
        t.regs[14] = z.regs[14] ∧ t.regs[15] = z.regs[15] ∧ t.ram = z.ram))
    (write : transaction g.h (barState i bars) [] [⟨0xcfc,4,v⟩] = some (barState i next)) :
    Block g x {latch := a,bars} (fun y p => y.pc = outPC+5 ∧ y.sp = 0x123fec0 ∧
      AtProgram saved i y ∧ Kept 0x123fec0 x.ram y.ram ∧ p = barState i next) := by
  refine Block.bind (addrCall.output (g := g) (port := 0xcf8) (v := barAddr i) ip sp back di si
    (select {latch := a,bars} (barAddr i) (bar_selected hi bars))) ?_
  rintro z q ⟨addr,rfl⟩
  refine Block.cert (data addr.ip ((addr.keep 3 (by decide) (by decide)).trans bx)) ?_
  rintro t ⟨atData,port,val,stack,idx,status,mem⟩
  have kept : Kept 0x123fec0 x.ram t.ram := by rw [mem]; exact addr.kept
  refine Block.bind (dataCall.output (g := g) (port := 0xcfc) (v := v)
    atData (stack.trans addr.sp) kept.back port val write) ?_
  rintro u r ⟨done,rfl⟩
  refine Block.done ⟨done.ip,done.sp,⟨?_,?_⟩,kept.trans done.kept,rfl⟩
  · exact (done.keep 14 (by decide) (by decide)).trans
      (idx.trans ((addr.keep 14 (by decide) (by decide)).trans inv.1))
  · exact (done.keep 15 (by decide) (by decide)).trans
      (status.trans ((addr.keep 15 (by decide) (by decide)).trans inv.2))

theorem program_start (site : PrepCert.Site pc (PrepCert.Form.xor32X 0x45 0xf6))
    (ip : x.pc = pc) (text : inText (pc+3)) (sp : x.sp = 0x123fec0) (back : Low x.ram)
    (step : WritesBar g (pc+3) endPC (AtProgram x.regs[15]) bars next)
    (lb : bars.length = 6) (la : next.length = 6) :
    Block g x {latch := a,bars} (Wrote endPC (AtProgram x.regs[15]) x.ram next) := by
  refine Block.cert (clear_index site ip text) ?_
  rintro y ⟨pc',regs,mem⟩
  have stack : y.sp = 0x123fec0 := by
    change y.regs[4] = _
    simpa [regs] using (show x.regs[4] = _ from sp)
  have init : AtProgram x.regs[15] 0 y := by
    unfold AtProgram
    rw [regs]
    simp [bump]
  rw [← mem] at back ⊢
  exact step.all lb la pc' stack back init

end Kernel.Proofs.Direct.PrepPci
