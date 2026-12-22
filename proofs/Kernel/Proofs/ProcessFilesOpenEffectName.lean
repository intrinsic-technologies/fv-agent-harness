import Kernel.Proofs.ProcessFilesOpenEffectCopySpec
import Kernel.Proofs.FsSyscallOpenName

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.Effect
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
open Paths (nameByte nameUpdate)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {m : Ram} {x : View} {i j : Nat}

theorem copyNameLoop (m : Ram) (hi : i < 256) (fuel : Nat) (stop : j + fuel = 60)
    (hj : j < 60) :
    ∃ cost n, Frame (Paths.nameOutside i) m n ∧ Copied i j m n ∧
      ∀ x, OpenWriting m i x → x.pc = 0x203c10 → x.regs[0] = bump j →
        PhysicalJournal.Cert cost x (OpenNamed n i) := by
  induction fuel generalizing j m with
  | zero => omega
  | succ remaining ih =>
    by_cases nul : Paths.nameByte m j = 0
    · refine ⟨3+2,_,Paths.nameFrame m 0 hi (Nat.le_of_lt hj),
        .stop (Nat.le_of_lt hj) (.inr nul),
        fun x h pc ax => AvoidCert.bind (n := 3) (k := 2) (h.probeName pc ax hj) ?_⟩
      rintro y ⟨ip,atJ,_,r⟩
      exact r.endName (ip.trans (ite_eq_left nul)) atJ hi (Nat.le_of_lt hj)
    have written := Paths.nameFrame m (Paths.nameByte m j) hi (Nat.le_of_lt hj)
    have advance : ∀ x, OpenWriting m i x → x.pc = 0x203c10 → x.regs[0] = bump j →
        PhysicalJournal.Cert (3+4) x (fun y =>
          y.pc = (if j+1 = 60 then 0x203c26 else 0x203c10) ∧ y.regs[0] = bump (j+1) ∧
          OpenWriting (Paths.nameUpdate m i j (Paths.nameByte m j)) i y) := by
      intro x h pc ax
      refine AvoidCert.bind (n := 3) (k := 4) (h.probeName pc ax hj) ?_
      rintro y ⟨ip,atJ,cl,r⟩
      exact r.storeName (ip.trans (ite_eq_right nul)) atJ cl hi hj
    by_cases last : j+1 = 60
    · have ending : Copied i (j+1) (Paths.nameUpdate m i j (Paths.nameByte m j))
          (Paths.nameUpdate (Paths.nameUpdate m i j (Paths.nameByte m j)) i 60 0) := by
        rw [last]
        exact .stop (by decide) (.inl rfl)
      refine ⟨7+(1+2),_,written.trans (Paths.nameFrame _ 0 hi (j := 60) (by decide)),
        .step hj nul ending,
        fun x h pc ax => AvoidCert.bind (n := 7) (k := 1+2) (advance x h pc ax) ?_⟩
      rintro y ⟨ip,_,r⟩
      refine AvoidCert.bind (n := 1) (k := 2) (r.limitName (ip.trans (ite_eq_left last))) ?_
      rintro z ⟨endPc,atLimit,t⟩
      exact t.endName endPc atLimit hi (by decide)
    obtain ⟨cost,n,frame,copied,run⟩ :=
      ih (j := j+1) (Paths.nameUpdate m i j (Paths.nameByte m j)) (by omega) (by omega)
    refine ⟨7+cost,n,written.trans frame,.step hj nul copied,
      fun x h pc ax => AvoidCert.bind (n := 7) (k := cost) (advance x h pc ax) ?_⟩
    rintro y ⟨ip,atNext,r⟩
    exact run y r (ip.trans (ite_eq_right last)) atNext

theorem copiedName (h : OpenCleared m i x) (hi : i < 256) :
    ∃ cost n, Frame (Paths.nameOutside i) (openHeadRam x.ram i) n ∧
      Copied i 0 (openHeadRam x.ram i) n ∧
      PhysicalJournal.Cert (14+cost) x (OpenNamed n i) := by
  obtain ⟨cost,n,frame,copied,run⟩ := copyNameLoop (openHeadRam x.ram i) hi 60 (j := 0) rfl (by decide)
  refine ⟨cost,n,frame,copied,AvoidCert.bind (n := 14) (k := cost) (h.header hi) ?_⟩
  rintro z ⟨ip,ax,t⟩
  exact run z t ip ax

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.Effect
