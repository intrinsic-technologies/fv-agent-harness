import Kernel.Proofs.ColdTrace
import Kernel.Proofs.DescriptorRead
import Kernel.Proofs.InterruptBuffer
import Kernel.Proofs.InterruptPush
import Kernel.Proofs.CertificateLift

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Nmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open Kernel.Spec.Guarantees.Definitions DescriptorRead

structure Context (s : BusCpu) : Prop where
  tables : Tables s
  backed : InterruptFrame.Backed s.external.ram
  ss : s.SS = kss
  vmx : s.VMX_Operation_Mode = .Outside_VMX_Operation
  nt : s.RFLAGS.extractLsb' 14 1 = 0
  vm : s.RFLAGS.extractLsb' 17 1 = 0

variable {s t : BusCpu} {e : PlatformEnv} {b c : PlatformState}
variable {w : InitialWorld} {sig : SignalSchedule} {i : Nat} {o : StepObs}

def ContextAt (e : PlatformEnv) (b : PlatformState) : Prop := Context (input e b)

theorem Context.boot (hb : Booted pin w e b) : ContextAt e b := by
  obtain ⟨d,hd,_⟩ := (entry hb).memory
  refine ⟨⟨?_,?_,?_,?_,Descriptors.boot hb⟩,InterruptFrame.boot hb,?_,?_,?_,?_⟩
  · rw [boot_entry_eq hb hd]
    change ({base := gdtBase w.layout, limit := 63} : Descriptor_Table_Register) = _
    rw [hb.1.1.layoutIsC6iMetal]; rfl
  · rw [boot_entry_eq hb hd]
    change ({base := idtBase w.layout, limit := 511} : Descriptor_Table_Register) = _
    rw [hb.1.1.layoutIsC6iMetal]; rfl
  · rw [boot_entry_eq hb hd]
    change mkBootSeg 0x30 (encodeBusyTssDescLo (tssBase w.layout)) 0 true false false false = _
    rw [hb.1.1.layoutIsC6iMetal]; rfl
  all_goals rw [boot_entry_eq hb hd]
  · rfl
  · rfl
  · rfl
  · change (2#64).extractLsb' 14 1 = 0; decide
  · change (2#64).extractLsb' 17 1 = 0; decide

omit [Kernel.Proofs.NetworkConfig] in
theorem Context.transfer (h : Context s) (fix : fixedPart t = fixedPart s)
    (tab : Frame Descriptors.Area s.external.ram t.external.ram)
    (back : InterruptFrame.Backed t.external.ram) : Context t :=
  ⟨h.tables.transfer fix tab,back,Eq.trans (congrArg (·.SS) fix) h.ss,
    Eq.trans (congrArg (·.VMX_Operation_Mode) fix) h.vmx,
    (extractLsb'_rflags_of_fixedPart fix 14 (by decide) (by decide) (by decide)).trans h.nt,
    (extractLsb'_rflags_of_fixedPart fix 17 (by decide) (by decide) (by decide)).trans h.vm⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Context.event (h : Context s) (ev : Asynchronous_Event_Type) (v : Int) :
    Context {s with Current_Event := ev, Interrupt_Vector := v} :=
  ⟨⟨h.tables.gdtr,h.tables.idtr,h.tables.tr,h.tables.ldtr,h.tables.installed⟩,
    h.backed,h.ss,h.vmx,h.nt,h.vm⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Context.raise (h : ContextAt e b) (x : Option AsyncSignal) :
    ContextAt e (raiseSignal x b) := by
  rcases x with _ | (_ | v)
  · exact h
  · exact Context.event h .NMI_Event b.cpu.Interrupt_Vector
  · exact Context.event h .Interrupt_Event (Int.ofNat v.val)

theorem Context.step (h : ContextAt e b) (ord : Ordinary w e sig i b c o) : ContextAt e c := by
  obtain ⟨_,_,_,ret,_⟩ := ord
  have pre := Context.raise h (sig i)
  apply Context.transfer (s := input e (raiseSignal (sig i) b)) pre ret.fixed
  · apply ret.frame.mono
    intro p hp
    unfold Descriptors.Area at hp
    unfold Workspace; omega
  · apply (Context.backed pre).frame
    apply ret.frame.mono
    intro p hp
    rw [InterruptFrame.inside] at hp
    unfold Workspace; omega

theorem rules {b₀ : PlatformState}
    (h : Handler w e sig b₀ (ColdEdge w e sig) (ContextAt e)) :
    Rules w e sig b₀ (ColdEdge w e sig) (ContextAt e) :=
  ⟨fun inv edge ord => ⟨ord.cold edge,Context.step inv ord⟩,h⟩

end Kernel.Proofs.Direct.Nmi
