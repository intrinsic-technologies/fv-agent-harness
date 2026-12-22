import Kernel.Proofs.FsSyscallPipe2Created
import Kernel.Proofs.PrepParamsBranches

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll ReleaseP)
open Kernel.Proofs.KernelObjects.FdPipe (firstFree procAddr slotAddr)
open Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc.Inline (value firstCost secondCost Result)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {m : Ram} {a : Addr} {u x : View} {p : Fin 16} {U : Fin 4 → Prop}

theorem firstFree_cases : ∀ (k i : Nat),
    (firstFree m a i k = -24 ∧ ∀ j, i ≤ j → j < i+k →
      memLoad m (slotAddr a (BitVec.ofNat 64 j)) 16 ≠ 0) ∨
    ∃ j, i ≤ j ∧ j < i+k ∧ firstFree m a i k = BitVec.ofNat 64 j ∧
      memLoad m (slotAddr a (BitVec.ofNat 64 j)) 16 = 0 ∧
      ∀ l, i ≤ l → l < j → memLoad m (slotAddr a (BitVec.ofNat 64 l)) 16 ≠ 0
  | 0, i => .inl ⟨rfl,fun j lo hi => absurd hi (by omega)⟩
  | k+1, i => by
    rw [firstFree]
    by_cases z : memLoad m (slotAddr a (BitVec.ofNat 64 i)) 16 = 0
    · rw [ite_eq_left z]
      exact .inr ⟨i,Nat.le_refl _,by omega,rfl,z,fun l lo hi => absurd hi (by omega)⟩
    · rw [ite_eq_right z]
      rcases firstFree_cases k (i+1) with ⟨eq,busy⟩ | ⟨j,lo,hi,eq,free,busy⟩
      · refine .inl ⟨eq,fun j lo hi => ?_⟩
        by_cases e : j = i
        · subst e; exact z
        · exact busy j (by omega) (by omega)
      · refine .inr ⟨j,by omega,by omega,eq,free,fun l a b => ?_⟩
        by_cases e : l = i
        · subst e; exact z
        · exact busy l (by omega) b

theorem test_sign (af : Bool) (v : Addr) : condHolds 8#4 (testSpec af v v) = v.msb := by
  change (v &&& v).msb = v.msb
  rw [BitVec.and_self]

theorem small_msb {f : Nat} (hf : f < 32) : (BitVec.ofNat 64 f).msb = false := by
  simp [BitVec.msb_eq_decide]
  omega

theorem full_msb : (-24 : Addr).msb = true := by decide

theorem firstA (pc : u.pc = 0x202d18) (arg : u.regs[14] = procAddr p) :
    Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP U) (2 + firstCost u.ram p) u
      (fun y => y.pc = 0x202d3c ∧ y.regs[0] = value u.ram p 0 ∧ KeepsRegs [0] u.regs y.regs ∧
        y.ram = u.ram) := by
  have pre : Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP U) 2 u (fun y => y.pc = 0x202d20 ∧
      y.regs[0] = 0 ∧ KeepsRegs [0] u.regs y.regs ∧ y.ram = u.ram) := by
    apply AvoidCert.atPc pc
    slot_avoid_step (mark _ _ ip202d18 rfl unchanged) with [Direct.Form.xor32]
    slot_avoid_step (mark _ _ ip202d1a rfl unchanged) with [Direct.Form.nop]
    apply AvoidCert.done
    refine ⟨rfl,by simp,?_,rfl⟩
    intro j hj keep
    simp at keep
    simp [Ne.symm keep]
  refine pre.bind fun y ⟨py,ay,ky,my⟩ => ?_
  have argy : y.regs[14] = procAddr p := (ky 14 (by decide) (by decide)).trans arg
  have scan := FsRecovery.Close.ReleaseP.ofJournal (U := U)
    (Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.WordCompare.Alloc.Inline.Pipe2.scanFirst
      p py argy ay)
  rw [my] at scan
  refine scan.weaken fun z h => ⟨h.pc,h.value,ky.trans h.regs,
    h.ram.trans my⟩

theorem jsFirst {y : View} {v : Addr} (pc : y.pc = 0x202d3c) (ax : y.regs[0] = v) :
    Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP U) 2 y (fun z =>
      z.pc = (if v.msb then 0x202d09 else 0x202d41) ∧ z.regs = y.regs ∧ z.ram = y.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip202d3c rfl unchanged) with [Form.test64,ax]
  refine AvoidCert.jcc (mark _ _ ip202d3f rfl unchanged) 0x202d09 0x202d41
    (by decide +kernel) rfl (by decide) rfl ?_
  all_goals try direct_normalize
  apply AvoidCert.done
  refine ⟨?_,rfl,rfl⟩
  simp only [test_sign]

theorem jsSecond {y : View} {v : Addr} (pc : y.pc = 0x202d79) (r12 : y.regs[12] = v) :
    Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP U) 2 y (fun z =>
      z.pc = (if v.msb then 0x202de8 else 0x202d7e) ∧ z.regs = y.regs ∧ z.ram = y.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip202d79 rfl unchanged) with [Form.test64,r12]
  refine AvoidCert.jcc (mark _ _ ip202d7c rfl unchanged) 0x202de8 0x202d7e
    (by decide +kernel) rfl (by decide) rfl ?_
  all_goals try direct_normalize
  apply AvoidCert.done
  refine ⟨?_,rfl,rfl⟩
  simp only [test_sign]

theorem fullSecond {y : View} (pc : y.pc = 0x202de8) (r12 : y.regs[12] = -24) :
    Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP U) 2 y (fun z =>
      z.pc = 0x202d09 ∧ z.regs[0] = -24 ∧ KeepsRegs [0] y.regs z.regs ∧ z.ram = y.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip202de8 rfl unchanged) with [r12]
  refine AvoidCert.jump (mark _ _ ip202deb rfl unchanged) 0x202d09 (by decide +kernel) (by decide)
    rfl ?_
  apply AvoidCert.done
  refine ⟨rfl,by simp,?_,rfl⟩
  intro j hj keep
  simp at keep
  simp [Ne.symm keep]

theorem prepLast {y : View} (pc : y.pc = 0x202d41) (ax : y.regs[0] = BitVec.ofNat 64 31) :
    Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP U) 4 y (fun z =>
      z.pc = 0x202d79 ∧ z.regs[12] = -24 ∧ KeepsRegs [1,12] y.regs z.regs ∧ z.ram = y.ram) := by
  have ja7 (a b : BitVec 32) : condHolds 7#4 (cmpSpec a b) = decide (b.toNat < a.toNat) :=
    PrepParams.cmp_ja a b
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip202d41 rfl unchanged) with [PrepMap.lea32,ax]
  slot_avoid_step (mark _ _ ip202d44 rfl unchanged) with [Form.signed32]
  slot_avoid_step (mark _ _ ip202d4b rfl unchanged) with [Form.cmp32]
  refine AvoidCert.jcc (mark _ _ ip202d4e rfl unchanged) 0x202d79 0x202d50
    (by decide +kernel) rfl (by decide) rfl ?_
  all_goals try direct_normalize
  refine AvoidCert.atPc (pc := 0x202d79) ?_ (AvoidCert.done ⟨rfl,?_,?_,rfl⟩)
  · simp [ja7,leaSpec]
  · simp
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]

theorem prepNext {y : View} {f : Nat} (hf : f < 31) (pc : y.pc = 0x202d41)
    (ax : y.regs[0] = BitVec.ofNat 64 f) :
    Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP U) 6 y (fun z =>
      z.pc = 0x202d60 ∧ z.regs[12] = -24 ∧ z.regs[1] = bump (f+1) ∧
      KeepsRegs [1,12] y.regs z.regs ∧ z.ram = y.ram) := by
  have ja7 (a b : BitVec 32) : condHolds 7#4 (cmpSpec a b) = decide (b.toNat < a.toNat) :=
    PrepParams.cmp_ja a b
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip202d41 rfl unchanged) with [PrepMap.lea32,ax]
  slot_avoid_step (mark _ _ ip202d44 rfl unchanged) with [Form.signed32]
  slot_avoid_step (mark _ _ ip202d4b rfl unchanged) with [Form.cmp32]
  refine AvoidCert.jcc (mark _ _ ip202d4e rfl unchanged) 0x202d79 0x202d50
    (by decide +kernel) rfl (by decide) rfl ?_
  all_goals try direct_normalize
  refine AvoidCert.atPc (pc := 0x202d50) ?_ ?_
  · simp [ja7,leaSpec]
    omega
  slot_avoid_step (mark _ _ ip202d50 rfl unchanged) with [Form.move32]
  slot_avoid_step (mark _ _ ip202d52 rfl unchanged) with [Form.nop]
  apply AvoidCert.done
  refine ⟨rfl,by simp,?_,?_,rfl⟩
  · apply BitVec.eq_of_toNat_eq
    simp [bump,leaSpec] <;> omega
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]

structure ScansDone (p : Fin 16) (u w : View) : Prop where
  keep : KeepsRegs [0,1,12] u.regs w.regs
  ram : w.ram = u.ram
  result : (w.pc = 0x202d09 ∧ w.regs[0] = -24) ∨
    ∃ f0 f1, f0 < f1 ∧ f1 < 32 ∧ w.pc = 0x202d7e ∧ w.regs[0] = BitVec.ofNat 64 f0 ∧
      w.regs[12] = BitVec.ofNat 64 f1 ∧ firstFree u.ram (procAddr p) 0 32 = BitVec.ofNat 64 f0 ∧
      firstFree u.ram (procAddr p) (f0+1) (32-(f0+1)) = BitVec.ofNat 64 f1

theorem keep_sub {a b : View} {l l' : List Nat} (h : KeepsRegs l a.regs b.regs)
    (sub : ∀ j, j ∈ l → j ∈ l') : KeepsRegs l' a.regs b.regs :=
  fun j hj fr => h j hj (fun mem => fr (sub j mem))

theorem keep_eq {a b c : View} {l : List Nat} (h : KeepsRegs l a.regs b.regs)
    (eq : c.regs = b.regs) : KeepsRegs l a.regs c.regs := by
  rw [eq]; exact h

theorem scansA (pc : u.pc = 0x202d18) (arg : u.regs[14] = procAddr p) :
    ∃ n, Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP U) n u (ScansDone p u) := by
  have sub0 : ∀ j, j ∈ [0] → j ∈ [0,1,12] := by simp
  have sub1 : ∀ j, j ∈ [1,12] → j ∈ [0,1,12] := by simp
  rcases firstFree_cases (m := u.ram) (a := procAddr p) 32 0 with ⟨e1,_⟩ | ⟨f0,_,hf0,e1,_,_⟩
  · refine ⟨(2 + firstCost u.ram p) + 2,(firstA (U := U) pc arg).bind fun y hy => ?_⟩
    obtain ⟨py,ay,ky,my⟩ := hy
    have ay' : y.regs[0] = -24 := ay.trans e1
    refine (jsFirst (U := U) py ay').weaken fun z hz => ?_
    obtain ⟨pz,rz,mz⟩ := hz
    exact ⟨keep_eq (keep_sub ky sub0) rz,mz.trans my,.inl ⟨by rw [pz,full_msb]; rfl,by rw [rz]; exact ay'⟩⟩
  have hf0' : f0 < 32 := by omega
  have ay0 (y : View) (ay : y.regs[0] = value u.ram p 0) : y.regs[0] = BitVec.ofNat 64 f0 :=
    ay.trans e1
  by_cases last : f0 = 31
  · subst last
    refine ⟨(2 + firstCost u.ram p) + (2 + (4 + (2 + 2))),(firstA (U := U) pc arg).bind fun y hy => ?_⟩
    obtain ⟨py,ay,ky,my⟩ := hy
    refine (jsFirst (U := U) py (ay0 y ay)).bind fun z hz => ?_
    obtain ⟨pz,rz,mz⟩ := hz
    have pz' : z.pc = 0x202d41 := by simp [pz,small_msb (show 31 < 32 by decide)]
    refine (prepLast (U := U) pz' (by rw [rz]; exact ay0 y ay)).bind fun t ht => ?_
    obtain ⟨pt,r12t,kt,mt⟩ := ht
    refine (jsSecond (U := U) pt r12t).bind fun s hs => ?_
    obtain ⟨ps,rs,ms⟩ := hs
    have ps' : s.pc = 0x202de8 := by rw [ps,full_msb]; rfl
    refine (fullSecond (U := U) ps' (by rw [rs]; exact r12t)).weaken fun w hw => ?_
    obtain ⟨pw,aw,kw,mw⟩ := hw
    refine ⟨?_,by rw [mw,ms,mt,mz,my],.inl ⟨pw,aw⟩⟩
    intro j hj fr
    simp at fr
    have a : j ∉ [0] := by simp [fr.1]
    have b : j ∉ [1,12] := by simp [fr.2.1,fr.2.2]
    rw [kw j hj a,rs,kt j hj b,rz]
    exact ky j hj a
  · have small : f0 < 31 := by omega
    rcases firstFree_cases (m := u.ram) (a := procAddr p) (32-(f0+1)) (f0+1) with
      ⟨e2,_⟩ | ⟨f1,lo1,hf1,e2,_,_⟩
    · refine ⟨(2 + firstCost u.ram p) + (2 + (6 + (secondCost u.ram p (f0+1) + (2 + 2)))),
        (firstA (U := U) pc arg).bind fun y hy => ?_⟩
      obtain ⟨py,ay,ky,my⟩ := hy
      refine (jsFirst (U := U) py (ay0 y ay)).bind fun z hz => ?_
      obtain ⟨pz,rz,mz⟩ := hz
      have pz' : z.pc = 0x202d41 := by simp [pz,small_msb hf0']
      refine (prepNext (U := U) small pz' (by rw [rz]; exact ay0 y ay)).bind fun t ht => ?_
      obtain ⟨pt,r12t,r1t,kt,mt⟩ := ht
      have argt : t.regs[14] = procAddr p := by
        rw [kt 14 (by decide) (by decide),rz,ky 14 (by decide) (by decide)]
        exact arg
      have scan := FsRecovery.Close.ReleaseP.ofJournal (U := U)
        (Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.WordCompare.Alloc.Inline.Pipe2.scanSecond
          p (by omega) pt argt r1t r12t)
      rw [mt,mz,my] at scan
      refine scan.bind fun s hs => ?_
      have r12s : s.regs[12] = -24 := hs.value.trans e2
      refine (jsSecond (U := U) hs.pc r12s).bind fun s' hs' => ?_
      obtain ⟨ps,rs,ms⟩ := hs'
      have ps' : s'.pc = 0x202de8 := by rw [ps,full_msb]; rfl
      refine (fullSecond (U := U) ps' (by rw [rs]; exact r12s)).weaken fun w hw => ?_
      obtain ⟨pw,aw,kw,mw⟩ := hw
      refine ⟨?_,by rw [mw,ms,hs.ram,mt,mz,my],.inl ⟨pw,aw⟩⟩
      intro j hj fr
      simp at fr
      have a : j ∉ [0] := by simp [fr.1]
      have b : j ∉ [1,12] := by simp [fr.2.1,fr.2.2]
      rw [kw j hj a,rs,hs.regs j hj b,kt j hj b,rz]
      exact ky j hj a
    · refine ⟨(2 + firstCost u.ram p) + (2 + (6 + (secondCost u.ram p (f0+1) + 2))),
        (firstA (U := U) pc arg).bind fun y hy => ?_⟩
      obtain ⟨py,ay,ky,my⟩ := hy
      refine (jsFirst (U := U) py (ay0 y ay)).bind fun z hz => ?_
      obtain ⟨pz,rz,mz⟩ := hz
      have pz' : z.pc = 0x202d41 := by simp [pz,small_msb hf0']
      refine (prepNext (U := U) small pz' (by rw [rz]; exact ay0 y ay)).bind fun t ht => ?_
      obtain ⟨pt,r12t,r1t,kt,mt⟩ := ht
      have argt : t.regs[14] = procAddr p := by
        rw [kt 14 (by decide) (by decide),rz,ky 14 (by decide) (by decide)]
        exact arg
      have scan := FsRecovery.Close.ReleaseP.ofJournal (U := U)
        (Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.WordCompare.Alloc.Inline.Pipe2.scanSecond
          p (by omega) pt argt r1t r12t)
      rw [mt,mz,my] at scan
      refine scan.bind fun s hs => ?_
      have hf1' : f1 < 32 := by omega
      have r12s : s.regs[12] = BitVec.ofNat 64 f1 := hs.value.trans e2
      refine (jsSecond (U := U) hs.pc r12s).weaken fun w hw => ?_
      obtain ⟨pw,rw',mw⟩ := hw
      have a0 : w.regs[0] = BitVec.ofNat 64 f0 := by
        rw [rw',hs.regs 0 (by decide) (by decide),kt 0 (by decide) (by decide),rz]
        exact ay0 y ay
      refine ⟨?_,by rw [mw,hs.ram,mt,mz,my],.inr ⟨f0,f1,by omega,hf1',by simp [pw,small_msb hf1'],
        a0,by rw [rw']; exact r12s,e1,e2⟩⟩
      intro j hj fr
      simp at fr
      have a : j ∉ [0] := by simp [fr.1]
      have b : j ∉ [1,12] := by simp [fr.2.1,fr.2.2]
      rw [rw',hs.regs j hj b,kt j hj b,rz]
      exact ky j hj a

end Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
