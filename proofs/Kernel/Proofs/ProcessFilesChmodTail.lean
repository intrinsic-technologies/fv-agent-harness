import Kernel.Proofs.VisitChmodBody

namespace Kernel.Proofs.Direct.SlotModel.FsRun.VisitChmod
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (Regs entryAddr fieldAddr)
open Kernel.Proofs.KernelObjects.Ramfs (inoUid)
open FamilyFiles
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {rs : Regs} {i : Fin 16} {m : Ram} {y z : View}

def Result (rs : Regs) (i : Fin 16) (y z : View) : Prop :=
  (∃ r : Addr, r.msb = true ∧ ChmodReturn rs y.ram r z) ∨
  ∃ n, y.regs[0] = 0 ∧ (memLoad y.ram 0x123fefc 32).toNat = n ∧
    n < 256 ∧ inoUid y.ram n = memLoad y.ram (fieldAddr i 700) 32 ∧
    ChmodReturn rs (chmodUpdate y.ram n rs[2]) 0 z

theorem Result.done (out : Result rs i y z) : ChmodDone rs y.ram i z := by
  rcases out with ⟨r,bad,back⟩ | ⟨n,_,_,hn,own,back⟩
  · refine ⟨r,?_,_,back,.inl rfl⟩
    intro eq
    exact absurd bad (by rw [eq]; decide)
  exact ⟨0,by decide,_,back,.inr ⟨n,hn,own,rfl⟩⟩

theorem finish (h : ChmodResolved rs m y) (proc : rs[7] = entryAddr i)
    (bad : y.regs[0] ≠ 0 → y.regs[0].msb = true) :
    ∃ k, FamilyFiles.Framed.Proof k y (Result rs i y) := by
  by_cases ok : y.regs[0] = 0
  · have load := FamilyFiles.Framed.chmodInode h ok
    rcases h.success ok with small | miss
    · let n := (memLoad y.ram 0x123fefc 32).toNat
      have hn : n < 256 := small
      have owner : FamilyFiles.Framed.Proof 11 y (ChmodOwner rs y.ram i n) := by
        apply AvoidCert.bind (k := 5) load
        intro z got
        apply FamilyFiles.Framed.chmodOwner _ proc hn
        unfold n
        rw [BitVec.ofNat_toNat]
        exact got
      by_cases own : inoUid y.ram n = memLoad y.ram (fieldAddr i 700) 32
      · refine ⟨23,owner.bind (k := 12) ?_⟩
        intro z check
        apply AvoidCert.bind (k := 5) (FamilyFiles.Framed.chmodStore check hn own)
        intro u ep
        have saved := (chmodSaved hn rs[2] y.ram 0x123ff00 (by decide) (by decide)).trans h.saved
        have ret := (chmodSaved hn rs[2] y.ram 0x123ff18 (by decide) (by decide)).trans h.ret
        exact (FamilyFiles.Framed.ChmodExit.finish ep saved ret).weaken fun _ out =>
          .inr ⟨n,ok,rfl,hn,own,out⟩
      · refine ⟨16,owner.bind (k := 5) ?_⟩
        intro z check
        have pc := check.pc
        rw [ite_eq_right own] at pc
        have ep : ChmodExit rs y.ram 0xffffffffffffffff z :=
          ⟨pc,check.sp,check.stride,check.ax,check.ram⟩
        exact (FamilyFiles.Framed.ChmodExit.finish ep h.saved h.ret).weaken fun _ out =>
          .inl ⟨_,by decide,out⟩
    · rw [miss] at load
      refine ⟨13,load.bind (k := 7) ?_⟩
      intro z got
      apply AvoidCert.bind (k := 5) (FamilyFiles.Framed.chmodMissing got)
      intro u ep
      exact (FamilyFiles.Framed.ChmodExit.finish ep h.saved h.ret).weaken fun _ out =>
        .inl ⟨_,by decide,out⟩
  · exact ⟨7,(FamilyFiles.Framed.chmodFailed h ok).weaken fun _ out => .inl ⟨_,bad ok,out⟩⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.VisitChmod
