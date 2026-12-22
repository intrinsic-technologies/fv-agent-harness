import Kernel.Proofs.UserFaultReady
import Kernel.Proofs.UserFaultReject
import Kernel.Proofs.RunNmiGate

namespace Kernel.Proofs.Direct.UserFault
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open DescriptorRead
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {e : Vectored_Event_Type} {v : Int}

theorem restricted (hc : RunNmi.Access inst s) (h : Tables s) (more : Installed s.external.ram)
    (e : Vectored_Event_Type) (hv : 0 ≤ v ∧ v < 32) : Restricted s e v := by
  let j : Fin 32 := ⟨v.toNat,by omega⟩
  have read := RunNmi.gateLow hc h j e (more.gates j).1
  refine ⟨RunNmi.gate j,?_,RunNmi.gateType j,RunNmi.gateDpl (afterLinear s) j⟩
  have sel : BitVec.ofInt 16 v = RunNmi.selector j := by
    unfold RunNmi.selector
    rw [← BitVec.ofInt_natCast,show (j.val : Int) = v from Int.toNat_of_nonneg hv.1]
  rw [sel]
  rw [show (j.val : Int) = v from Int.toNat_of_nonneg hv.1] at read
  exact read

theorem software (h : Ready inst i s) (he : Software e)
    (hv : 0 ≤ v ∧ v ≤ 255) (ip : Addr) :
    (Take_Interrupt e v ip).run s =
      (.error (.raised (.Exception_Info (protection v))),refused (extZero s) v) := by
  apply reject h.access.machine h.tables h.user h.vm h.active he hv _ ip
  intro low
  let z := probe (extZero s)
  have hc := h.access.machine
  have hm : Walk.Machine inst z :=
    ⟨⟨hc.cr0,hc.pat,hc.deft,hc.fixed,hc.base,hc.mask⟩,
      hc.env,hc.cr4,hc.nxe,hc.lme,hc.lma,hc.cr3⟩
  have hz : RunNmi.Access inst z :=
    ⟨hm,h.access.flat,h.access.cpl,h.access.debug,h.access.boot,h.access.root⟩
  have ht : Tables z :=
    ⟨h.tables.gdtr,h.tables.idtr,h.tables.tr,h.tables.ldtr,h.tables.installed⟩
  exact restricted hz ht h.more e ⟨hv.1,low⟩

omit inst in
theorem refused_replay {t : BusCpu} {es : List (String × String)} {m n : Ram}
    (v : Int) (p : UserInstr.ReplayWith es s t m n) :
    UserInstr.ReplayWith es (refused (extZero s) v) (refused (extZero t) v) m n := by
  unfold refused
  split
  · refine ⟨?_,?_,p.uart,p.stores,p.bytes⟩
    · change ("isa.memory","load") :: t.traceEventsRev =
        (("isa.memory","load") :: s.traceEventsRev) ++ es
      rw [p.trace]
      rfl
    · rw [← p.cpu]; rfl
  · refine ⟨p.trace,?_,p.uart,p.stores,p.bytes⟩
    rw [← p.cpu]; rfl

end Kernel.Proofs.Direct.UserFault
