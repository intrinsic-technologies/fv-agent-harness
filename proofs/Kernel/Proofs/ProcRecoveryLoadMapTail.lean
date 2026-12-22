import Kernel.Proofs.ProcRecoveryLoadMapCall

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86 X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
open UserMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def mapNext (page stop : Addr) : Addr :=
  if (page+4096).toNat < stop.toNat then 0x206340 else 0x206360

variable {i : Fin 16} {s page stop : Addr} {y z u : View}

theorem Page.increment (p : Page page stop) :
    (page+4096).toNat = page.toNat+4096 ∧
    (page+4096).toNat % 4096 = 0 ∧ 0x100000000 ≤ (page+4096).toNat :=
  map_step_bounds p.aligned p.low p.more p.high

theorem Page.next (p : Page page stop) (more : (page+4096).toNat < stop.toNat) :
    Page (page+4096) stop :=
  ⟨p.increment.2.1,p.increment.2.2,more,p.high⟩

theorem Page.covers (p : Page page stop) {m : Ram} (mapped : Mapped m i page)
    {va : Addr} (lo : page.toNat ≤ va.toNat) (hi : va.toNat < (page+4096).toNat) :
    Mapped m i va := by
  have := p.aligned
  have := p.increment.1
  exact mapped.same_page (by omega)

theorem mapTail (c : MapCall i s page stop y z)
    (r : MapPost i page (s-120) 0x20634b z u) :
    Cert 5 u (fun t => MapAt i s (mapNext page stop) (page+4096) stop t ∧ t.ram = u.ram) := by
  have addr := (r.regs 3 (by decide) (by decide)).trans c.addr
  have last := (r.regs 14 (by decide) (by decide)).trans c.last
  have sp : u.regs[4] = s-112 := by rw [r.sp]; bv_omega
  have jump (a b : Addr) : condHolds 2#4 (cmpSpec a b) = decide (a.toNat < b.toNat) := rfl
  apply Cert.atPc r.pc
  reg_step ip20634b with [Form.test64,r.result]
  direct_jcc32 ip20634e to 0x2064cb else 0x206354
  refine Cert.atPc (pc := 0x206354) ?_ ?_
  · rfl
  reg_step ip206354 with [addr]
  reg_step ip20635b with [Form.cmp64,last]
  direct_jcc ip20635e to 0x206340 else 0x206360
  apply Cert.done
  refine ⟨⟨⟨?_,?_,?_⟩,?_,?_,?_⟩,rfl⟩
  · simpa using sp
  · simpa using (r.regs 5 (by decide) (by decide)).trans c.bp
  · simpa using (r.regs 12 (by decide) (by decide)).trans c.proc
  · simp [jump,mapNext]
  · simp
  · simpa using last

end Kernel.Proofs.Direct.ProcRecovery.Load
