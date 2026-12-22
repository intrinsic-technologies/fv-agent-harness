import Kernel.Proofs.PrepParamsLengthSites
import Kernel.Proofs.PrepParamsLengthState

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepParams
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {x y : View} {i n : Nat}
variable {Q : View → Prop}

theorem LengthLoop.check (h : Entry w l e x) (s : LengthLoop l x i y)
    (hi : i ≤ l.command.size) (zero : Bool)
    (branch : condHolds 4 (cmpSpec (memLoad y.ram (l.cmd + bump i) 8) 0) = zero)
    (cont : ∀ flags : Addr, PrepCert.Cert w l n
      ⟨if zero then 0x207011 else 0x207006,y.regs,flags,y.ram⟩ Q) :
    PrepCert.Cert w l (n+2) y Q := by
  have mem := command_bytes (h.length_valid s)
  have inRange : i < (l.command.data.toList ++ [0]).length := by
    rw [List.length_append,Array.length_toList]
    exact Nat.lt_succ_of_le hi
  refine .issue ip207000 s.pc ?_ (fun _ => ⟨?_,trivial,?_⟩)
  · simpa [PrepCert.Form.cmpMemImm8,loadForm,View.ea,View.reg,Disp.value,s.idx,s.src,bump]
      using mem.read inRange
  · change inText (y.pc + 4)
    rw [s.pc]
    unfold inText
    decide
  · simp only [PrepCert.Form.cmpMemImm8,loadForm,ReadAction.eval,Effect.apply,Write.ram]
    simp [View.ea,View.reg,Disp.value,AddrMode.tail,s.pc,s.idx,s.src]
    refine .issue ip207004 rfl (fun _ => by change (0x207011#64).toNat < 2^30; decide) (fun _ => ⟨?_,trivial,?_⟩)
    · simp only [Form.jcc]
      split <;> unfold inText <;> decide
    · simp only [Form.jcc,Effect.apply,Write.ram,StatusFlags.ofRFLAGS_store]
      rw [← branch] at cont
      exact cont _

theorem LengthLoop.cycle (h : Entry w l e x) (s : LengthLoop l x i y)
    (hi : i < l.command.size) : PrepCert.Cert w l 5 y (LengthLoop l x (i+1)) := by
  obtain ⟨first,last⟩ := h.before_end s hi
  refine LengthLoop.check h s (Nat.le_of_lt hi) false first ?_
  intro flags
  refine .issue ip207006 rfl trivial (fun _ => ⟨by change inText 0x207009; unfold inText; decide,trivial,?_⟩)
  direct_regs [s.idx]
  refine .issue ip207009 rfl trivial (fun _ => ⟨by change inText 0x20700c; unfold inText; decide,trivial,?_⟩)
  direct_regs [Form.cmp64,s.bound]
  refine .issue ip20700c rfl ?_ (fun _ => ⟨?_,trivial,?_⟩)
  · intro _
    dsimp only
    decide +kernel
  · simp only [Form.jcc]
    split <;> unfold inText <;> decide
  · apply PrepCert.Cert.done
    simp only [Form.jcc,Effect.apply,Write.ram,StatusFlags.ofRFLAGS_store,last,ite_true]
    exact s.next _

end Kernel.Proofs.Direct.PrepParams
