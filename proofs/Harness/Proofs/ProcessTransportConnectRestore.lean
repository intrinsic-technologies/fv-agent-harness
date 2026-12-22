import Harness.Proofs.ProcessServiceLaunch
import Harness.Proofs.ProcessSlotTransport
import Harness.Proofs.Broker.Calls
import Harness.Proofs.Broker.SlotPatch
import Kernel.Proofs.ProcessSwitchServiceResume

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Layout Kernel.Spec.Guarantees Kernel.Spec.Platform
open _root_.Harness.Proofs.ProcessSlotTransport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {home : Window.Home} {pages : Window.Present} {p : Fin 16}
    {s t : Virtual.Cpu home pages} {trace : TraceStates} {k l : Nat} {x y : PlatformState}
    {ptr : Word} {n : Nat} {out : Word → Prop} {known more : Nat → Bool}

def resumeFlags (old ret : Word) : Word := (old &&& ~~~0xcd5#64) ||| (ret &&& 0xcd5#64)

theorem resumeFixed (old ret : Word) :
    clearDirectionFlag (clearStatusFlags (resumeFlags old ret)) =
      clearDirectionFlag (clearStatusFlags old) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [clearDirectionFlag,clearStatusFlags,resumeFlags,BitVec.getLsbD_and,BitVec.getLsbD_or]
  have eq : ∀ j : Fin 64, ∀ a b : Bool,
      (((a && (~~~0xcd5#64).getLsbD j.val) || (b && (0xcd5#64).getLsbD j.val)) &&
        (~~~0x8d5#64).getLsbD j.val && (~~~0x400#64).getLsbD j.val) =
        (a && (~~~0x8d5#64).getLsbD j.val && (~~~0x400#64).getLsbD j.val) := by decide
  exact eq ⟨i,hi⟩ _ _

def resumeGuest (s : Virtual.Cpu home pages) (y : PlatformState) (ptr : Word)
    (bs : Bytes) : Virtual.Cpu home pages :=
  { s with
    GPR := y.cpu.GPR
    RIP := y.cpu.RIP
    RFLAGS := resumeFlags s.RFLAGS y.cpu.RFLAGS
    external := Window.virtual home pages (Virtual.place home s.external.ram ptr bs) }

theorem resumeGuestFixed (s : Virtual.Cpu home pages) (y : PlatformState) (ptr : Word)
    (bs : Bytes) : fixedPart (resumeGuest s y ptr bs) = fixedPart s := by
  simp only [fixedPart,resumeGuest,beforeFetch,resetStepFields,resumeFixed]

theorem resumeGuestRegs (before : Agree p known s x)
    (fp : Kernel.Proofs.Direct.ProcessSwitch.Simd x y) (ptr : Word) (bs : Bytes) :
    RegAgree (fun _ => true) (resumeGuest s y ptr bs) y.cpu := by
  refine ⟨rfl,fun _ => rfl,?_,?_,before.regs.mxcsr.trans fp.mxcsr.symm⟩
  · intro i hi
    change (resumeFlags s.RFLAGS y.cpu.RFLAGS).getLsbD i = _
    have masks : (~~~0xcd5#64).getLsbD i = false ∧ (0xcd5#64).getLsbD i = true := by
      have h := hi.1
      simp only [flagBits,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    simp only [resumeFlags,BitVec.getLsbD_or,BitVec.getLsbD_and,masks.1,masks.2,
      Bool.and_false,Bool.and_true,Bool.false_or]
  · intro g
    exact (before.regs.xmm g).trans (fp.xmm g).symm

end JobChannel.HTTPS.Agent.ServiceElf.Transport
