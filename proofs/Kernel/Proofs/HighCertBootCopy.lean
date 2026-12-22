import Kernel.Proofs.HighCertBootGuard
import Kernel.Proofs.HighCertBootLow
import Kernel.Proofs.HighCertRanges

namespace Kernel.Proofs.Registry.PC.High.Guard
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Proofs.Direct
open Kernel.Proofs.Direct.HighCopy
open Kernel.Proofs.Direct.HighCert (OffKey)
open Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.HighCertBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {s ret dst d src a : Addr} {x y : View} {n i : Nat}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem zero_cycle_high (h : ZeroCaller s ret dst d x) (dest : OffKey w d 4096)
    (log : ∀ k, k < 4096 → J (d + bump k) 0)
    (hi : i < 512) (loop : ZeroLoop x s dst d i y) :
    Guard w D J 4 y (ZeroLoop x s dst d (i+1)) := by
  have pc : y.pc = 0x206f70 := loop.pc.trans (by simp [ZeroPage.next,Nat.ne_of_lt hi])
  have area : HighCert.Store x.ram dst d 4096 := ⟨.inl h.high,h.present⟩
  have stable : Stable D (ZeroPage.offset d i) 8 :=
    high_stable (h.high.sub (8*i) 8 (by omega))
  apply Guard.atPc pc
  refine Guard.memory (LoaderBoundary.Direction.stamp (HighCert.Site D) _ _
    (HighCert.ip206f70 (ZeroPage.offset d i) stable) rfl (by intro _ _; rfl))
    (HighCert.Form.storeImm_public _ _ _ (dest.sub (8*i) 8 (by omega))) rfl ?_ ?_ ?_ fun _ => ?_
  · direct_regs [HighCert.Form.storeImm,loop.ptr,loop.index,scaled]
    exact (area.keep loop.keep).sub (8*i) 8 (by omega)
  · intro _ p v mem _
    obtain ⟨k,hk,rfl,rfl⟩ := zero_log (d := d) hi mem
    exact log k hk
  · intro _ p v mem
    obtain ⟨k,hk,rfl,_⟩ := zero_log (d := d) hi mem
    have high : 2^32 ≤ (d + bump k).toNat := (h.high.byte hk).1
    unfold Window
    omega
  · exact Guard.ofGuard (zeroTail h hi loop)

theorem kzero_page (h : ZeroCaller s ret dst d x) (dest : OffKey w d 4096)
    (log : ∀ k, k < 4096 → J (d + bump k) 0) (hs : 0x1220000 ≤ s.toNat) :
    Guard w D J 2060 x (ZeroPost s ret dst d x) :=
  (Guard.ofGuard (zeroStart h hs)).bind (k := 2050) fun _ start =>
    (Guard.iterate (ZeroLoop x s dst d) (fun hi => zero_cycle_high h dest log hi)
      512 rfl start).bind (k := 2) fun _ done => Guard.ofGuard (zeroRestore h done)

theorem fill_cycle_high (h : FillCaller s ret dst d n x) (dest : OffKey w d n)
    (log : ∀ k, k < n → J (d + bump k) (Fill.value x))
    (hi : i < n) (loop : FillLoop x s dst d n i y) :
    Guard w D J 4 y (FillLoop x s dst d n (i+1)) := by
  have pc : y.pc = 0x206f00 := loop.pc.trans (by simp [Fill.next,Nat.ne_of_lt hi])
  have high := h.high (by omega)
  have area : HighCert.Store x.ram dst d n := ⟨.inl high,h.present⟩
  have index : y.regs[1] = bump i := loop.index.trans (ite_eq_right (by omega))
  have srcReg := loop.regs 6 (by decide) (by decide)
  apply Guard.atPc pc
  refine Guard.memory (LoaderBoundary.Direction.stamp (HighCert.Site D) _ _
    (HighCert.ip206f00 (d+bump i) (high_stable high i hi)) rfl (by intro _ _; rfl))
    (HighCert.Form.store8X_public _ _ _ (dest.sub i 1 hi)) rfl ?_ ?_ ?_ fun _ => ?_
  · direct_regs [HighCert.Form.store8X,loop.ptr,index]
    exact (area.keep loop.keep).sub i 1 hi
  · intro _ p v mem _
    change (p,v) ∈ (Write.store (d+bump i) (y.regs[6].setWidth 8)).journal at mem
    rw [srcReg] at mem
    obtain ⟨rfl,rfl⟩ := fill_log (x := x) (d := d) (i := i) mem
    exact log i hi
  · intro _ p v mem
    change (p,v) ∈ (Write.store (d+bump i) (y.regs[6].setWidth 8)).journal at mem
    rw [srcReg] at mem
    obtain ⟨rfl,_⟩ := fill_log (x := x) (d := d) (i := i) mem
    have bound : 2^32 ≤ (d + bump i).toNat := (high.byte hi).1
    unfold Window
    omega
  · direct_regs [HighCert.Form.store8X,srcReg]
    exact Guard.ofGuard (fillTail h hi loop)

theorem memset (h : FillCaller s ret dst d n x) (dest : OffKey w d n)
    (log : ∀ k, k < n → J (d + bump k) (Fill.value x)) (hs : 0x1220000 ≤ s.toNat) :
    Guard w D J (Fill.cost n) x (FillPost s ret dst d n x) :=
  (Guard.ofGuard (fillEntry h hs)).bind fun _ start =>
    (Guard.iterate (FillLoop x s dst d n) (fun hi => fill_cycle_high h dest log hi)
      n (Nat.zero_add n) start).bind fun _ done => Guard.ofGuard (fillRestore h done)

theorem copy_cycle (h : Caller s ret dst d src a n x)
    (source : OffKey w a n) (dest : OffKey w d n)
    (rd : Stable D a n) (wr : Stable D d n)
    (log : ∀ i, i < n → ∀ v, peek x.ram (a + bump i) = some v → ¬ Workspace (d + bump i) → J (d + bump i) v)
    (sep : d.toNat + n ≤ 0x62a9c6 ∨ 0x62a9dc ≤ d.toNat)
    (hi : i < n) (loop : Loop x s dst d a n i y) :
    Guard w D J 5 y (Loop x s dst d a n (i+1)) := by
  have pc : y.pc = 0x206e70 := loop.pc.trans (by simp [PrepCopy.next,Nat.ne_of_lt hi])
  have idx : y.regs[1] = bump i := loop.idx.trans (ite_eq_right (by omega))
  have srcReg := (loop.regs 6 (by decide) (by decide)).trans h.srcReg
  have inp := h.input (by omega)
  have out := h.area (by omega)
  apply Guard.atPc pc
  refine Guard.memory (LoaderBoundary.Direction.stamp (HighCert.Site D) _ _
    (HighCert.ip206e70 (a+bump i) (rd i hi)) rfl (by intro _ _; rfl))
    (HighCert.Form.read8_public _ _ (source.sub i 1 hi)) rfl ?_ ?_ (fun _ => NicExec.SafeJournal.nil) fun _ => ?_
  · direct_regs [HighCert.Form.read8,srcReg,idx]
    exact (inp.keep loop.mem.present).sub i 1 hi
  · intro _ _ _ mem
    cases mem
  direct_regs [HighCert.Form.read8]
  refine Guard.memory (LoaderBoundary.Direction.stamp (HighCert.Site D) _ _
    (HighCert.ip206e74 (d+bump i) (wr i hi)) rfl (by intro _ _; rfl))
    (HighCert.Form.store8X_public _ _ _ (dest.sub i 1 hi)) rfl ?_ ?_ ?_ fun _ => ?_
  · direct_regs [HighCert.Form.store8X,loop.ptr,idx]
    exact (out.keep loop.mem.present).sub i 1 hi
  · intro _ p v mem outside
    simp [HighCert.Form.store8X,View.reg,Direct.Form.operandReg,gprNumber,rexR] at mem
    obtain ⟨rfl,get⟩ := copy_log loop hi (inp.present i hi) mem
    exact log i hi v get outside
  · intro _ p v mem
    simp [HighCert.Form.store8X,View.reg,Direct.Form.operandReg,gprNumber,rexR] at mem
    obtain ⟨rfl,_⟩ := copy_log loop hi (inp.present i hi) mem
    have win := out.window i hi
    unfold Window at win ⊢
    omega
  · direct_regs [HighCert.Form.store8X]
    exact Guard.ofGuard (copyTail (h.buffers (by omega)) h.bound hi loop)

theorem memcpyOutside (h : Caller s ret dst d src a n x)
    (source : OffKey w a n) (dest : OffKey w d n)
    (rd : Stable D a n) (wr : Stable D d n)
    (log : ∀ i, i < n → ∀ v, peek x.ram (a + bump i) = some v → ¬ Workspace (d + bump i) → J (d + bump i) v)
    (sep : d.toNat + n ≤ 0x62a9c6 ∨ 0x62a9dc ≤ d.toNat)
    (hs : 0x1220000 ≤ s.toNat) :
    Guard w D J (cost n) x (Post s ret dst d a n x) :=
  let low : Inside Workspace s 8 :=
    ⟨by have := h.stack.1; omega,h.stack.2.1,fun p lo hi => h.stack.2.2 p lo (by omega)⟩
  (Guard.ofGuard (copyEntry (d := d) h.pc h.sp h.arg h.len low h.spill h.bound hs)).bind fun _ start =>
    (Guard.iterate (Loop x s dst d a n) (fun hi => copy_cycle h source dest rd wr log sep hi)
      n (Nat.zero_add n) start).bind fun _ done =>
        Guard.ofGuard (copyRestore h.stack h.target h.disjoint h.fetch h.len done)

theorem memcpy (h : Caller s ret dst d src a n x)
    (source : OffKey w a n) (dest : OffKey w d n)
    (rd : Stable D a n) (wr : Stable D d n) (log : Log J x.ram d a n)
    (hs : 0x1220000 ≤ s.toNat) (sep : d.toNat + n ≤ 0x62a9c6 ∨ 0x62a9dc ≤ d.toNat) :
    Guard w D J (cost n) x (Post s ret dst d a n x) :=
  memcpyOutside h source dest rd wr (fun i hi v get _ => log i hi v get) sep hs

theorem workspaceCopy (hw : valid w) (c : Caller s ret d d a a n x)
    (low : a.toNat+n ≤ 2^32) (rd : Stable D a n) (dst : Inside Workspace d n)
    (hs : 0x1220000 ≤ s.toNat) (sep : d.toNat + n ≤ 0x62a9c6 ∨ 0x62a9dc ≤ d.toNat) :
    Guard w D J (cost n) x (Post s ret d d a n x) :=
  memcpyOutside c (.low hw low) (.low hw (by have := dst.1; omega)) rd
    (input_stable (dst.mono fun _ => .inl)) (fun i hi _ _ off => (off (dst.byte i hi)).elim) sep hs

theorem zero_small_with {u : Fin 16} (hw : valid w) (ip : x.pc = 0x205480)
    (sp : x.regs[4] = s+16) (stack : Inside Workspace s 16)
    (back : UserRun.SlotBacked x.ram u) {t : Nat} (ht : t < 32) (l : Fin 512)
    (arg : x.regs[7] = SlotMap.base4K u t l) (hs : 0x1220000 ≤ s.toNat)
    (log : ∀ j, j < 4096 → J (SlotMap.base4K u t l + bump j) 0) :
    let p := SlotMap.base4K u t l
    Guard w D J 2061 x (Zeroed s 0x205485 (kva p) p x) :=
  (Guard.ofGuard (smallCall ip sp stack back ht l arg hs)).bind (k := 2060) fun _ c =>
    (Guard.kzero_page c.entry (HighCert.safeSmall hw u ht l).offKey log hs).weaken
      fun _ post => c.finish sp post

end Kernel.Proofs.Registry.PC.High.Guard
