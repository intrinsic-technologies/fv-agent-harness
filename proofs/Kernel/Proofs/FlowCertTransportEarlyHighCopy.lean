import Kernel.Proofs.FlowCertTransportEarlyHighJournal

namespace Kernel.Proofs.Direct.NetRun.Early.High.Guard
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Proofs.Direct
open Kernel.Proofs.Direct.HighCopy
open Kernel.Proofs.Direct.HighCert (OffKey)
open Kernel.Proofs.Direct.NetRun.Early.Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.HighCertBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {s ret dst d src a : Addr} {x y : View} {n i : Nat}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem copy_cycle (h : Caller s ret dst d src a n x)
    (source : OffKey w a n) (dest : OffKey w d n)
    (rd : Stable D a n) (wr : Stable D d n)
    (log : ∀ i, i < n → ∀ v, peek x.ram (a + bump i) = some v → ¬ Workspace (d + bump i) → J (d + bump i) v)
    (sep : d.toNat + n ≤ 0x62a988 ∨ 0x62a9dc ≤ d.toNat)
    (hi : i < n) (loop : Loop x s dst d a n i y) :
    Guard w D J 5 y (Loop x s dst d a n (i+1)) := by
  have pc : y.pc = 0x206e70 := loop.pc.trans (by simp [PrepCopy.next,Nat.ne_of_lt hi])
  have idx : y.regs[1] = bump i := loop.idx.trans (ite_eq_right (by omega))
  have srcReg := (loop.regs 6 (by decide) (by decide)).trans h.srcReg
  have inp := h.input (by omega)
  have out := h.area (by omega)
  apply Guard.atPc pc
  refine Guard.memory (Early.dirStamp (HighCert.Site D) _ _
    (HighCert.ip206e70 (a+bump i) (rd i hi)) rfl (by intro _ _; rfl) rfl)
    (HighCert.Form.read8_public _ _ (source.sub i 1 hi)) rfl ?_ ?_ (fun _ => Early.Journal.nil) fun _ => ?_
  · direct_regs [HighCert.Form.read8,srcReg,idx]
    exact (inp.keep loop.mem.present).sub i 1 hi
  · intro _ _ _ mem
    cases mem
  direct_regs [HighCert.Form.read8]
  refine Guard.memory (Early.dirStamp (HighCert.Site D) _ _
    (HighCert.ip206e74 (d+bump i) (wr i hi)) rfl (by intro _ _; rfl) rfl)
    (HighCert.Form.store8X_public _ _ _ (dest.sub i 1 hi)) rfl ?_ ?_ ?_ fun _ => ?_
  · direct_regs [HighCert.Form.store8X,loop.ptr,idx]
    exact (out.keep loop.mem.present).sub i 1 hi
  · intro _ p v mem outside
    simp [HighCert.Form.store8X,View.reg,Direct.Form.operandReg,gprNumber,rexR] at mem
    obtain ⟨rfl,get⟩ := copy_log loop hi (inp.present i hi) mem
    exact log i hi v get outside
  · intro _
    apply Early.Journal.offCounters
    intro p v mem
    simp [HighCert.Form.store8X,View.reg,Direct.Form.operandReg,gprNumber,rexR] at mem
    obtain ⟨rfl,_⟩ := copy_log loop hi (inp.present i hi) mem
    have win := out.window i hi
    unfold Window at win
    omega
  · direct_regs [HighCert.Form.store8X]
    exact Guard.ofGuard (copyTail (h.buffers (by omega)) h.bound hi loop)

theorem memcpyOutside (h : Caller s ret dst d src a n x)
    (source : OffKey w a n) (dest : OffKey w d n)
    (rd : Stable D a n) (wr : Stable D d n)
    (log : ∀ i, i < n → ∀ v, peek x.ram (a + bump i) = some v → ¬ Workspace (d + bump i) → J (d + bump i) v)
    (sep : d.toNat + n ≤ 0x62a988 ∨ 0x62a9dc ≤ d.toNat)
    (hs : 0x1220000 ≤ s.toNat) :
    Guard w D J (HighCopy.cost n) x (Post s ret dst d a n x) :=
  let low : Inside Workspace s 8 :=
    ⟨by have := h.stack.1; omega,h.stack.2.1,fun p lo hi => h.stack.2.2 p lo (by omega)⟩
  (Guard.ofGuard (copyEntry (d := d) h.pc h.sp h.arg h.len low h.spill h.bound hs)).bind fun _ start =>
    (Guard.iterate (Loop x s dst d a n) (fun hi => copy_cycle h source dest rd wr log sep hi)
      n (Nat.zero_add n) start).bind fun _ done =>
        Guard.ofGuard (copyRestore h.stack h.target h.disjoint h.fetch h.len done)

theorem memcpy (h : Caller s ret dst d src a n x)
    (source : OffKey w a n) (dest : OffKey w d n)
    (rd : Stable D a n) (wr : Stable D d n) (log : Log J x.ram d a n)
    (hs : 0x1220000 ≤ s.toNat) (sep : d.toNat + n ≤ 0x62a988 ∨ 0x62a9dc ≤ d.toNat) :
    Guard w D J (HighCopy.cost n) x (Post s ret dst d a n x) :=
  memcpyOutside h source dest rd wr (fun i hi v get _ => log i hi v get) sep hs

theorem workspaceCopy (hw : valid w) (c : Caller s ret d d a a n x)
    (low : a.toNat+n ≤ 2^32) (rd : Stable D a n) (dst : Inside Workspace d n)
    (hs : 0x1220000 ≤ s.toNat) (sep : d.toNat + n ≤ 0x62a988 ∨ 0x62a9dc ≤ d.toNat) :
    Guard w D J (HighCopy.cost n) x (Post s ret d d a n x) :=
  memcpyOutside c (.low hw low) (.low hw (by have := dst.1; omega)) rd
    (input_stable (dst.mono fun _ => .inl)) (fun i hi _ _ off => (off (dst.byte i hi)).elim) sep hs

end Kernel.Proofs.Direct.NetRun.Early.High.Guard
