import Kernel.Proofs.EntryRestoreRepReplay

namespace Kernel.Proofs.Direct.EntryRestore.Rep.Wipe
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.PageTable
open Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Statement
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

variable {j : Wipe} {i k : Nat} {w : InitialWorld} {e : PlatformEnv}
  {a b c : PlatformState} {o : StepObs} {sig : SignalSchedule}

theorem Cursor.raise (h : Cursor j i a) (x : Option AsyncSignal) :
    Cursor j i (raiseSignal x a) := by
  rcases x with _ | (_ | v) <;>
    exact ⟨h.left,h.ip,h.dst,h.zero,h.remaining,h.es,h.df,h.root,h.pt,h.mem⟩

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem stable {p : Addr} (hp : j.area p) (hw : valid w) :
    Resume.StableByte w p :=
  ⟨(separated hp hw).2.2.2.2.2,fun hit => (separated hp hw).2.1
    (nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid hit)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Cursor.fixedFrame (h : Cursor j i a)
    (svc : Nmi.LiveServiced w e a (j.postCpu i e a) c o) (hw : valid w) :
    Frame (Fixed w) a.cpu.external c.cpu.external :=
  svc.fixedFrame hw ((h.frame e).mono fun _ hp hit => (separated hit hw).1 hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem Cursor.keep (h : Cursor j i a)
    (svc : Nmi.LiveServiced w e a (j.postCpu i e a) c o) :
    Frame (fun p => ¬ j.area p ∧ Resume.StableByte w p) a.cpu.external c.cpu.external :=
  ((h.frame e).mono fun _ hp => hp.1).trans (svc.frame.mono fun _ hp => hp.2.2)

omit [Kernel.Proofs.NetworkConfig] in
theorem Cursor.tables (h : Cursor j i a)
    (svc : Nmi.LiveServiced w e a (j.postCpu i e a) c o) (hw : valid w) :
    Frame BootPT.area a.cpu.external c.cpu.external :=
  ((h.frame e).mono fun _ hp hit => (separated hit hw).2.2.2.1 hp).trans
    ((svc.region hw).mono fun _ hp => .inl (.inr (.inl hp)))

theorem Cursor.flags (h : Live.Ready w e (normalized a))
    (svc : Nmi.LiveServiced w e a (j.postCpu i e a) c o) :
    c.cpu.RFLAGS = (normalized a).cpu.RFLAGS ∧ Prelude.RFLAGS.ResumeFlagClear c.cpu.RFLAGS := by
  have eq : c.cpu.RFLAGS = (normalized a).cpu.RFLAGS := congrArg (·.RFLAGS) svc.cpu
  rw [eq]
  exact ⟨rfl,h.cpu.run.rf⟩

theorem Cursor.fixed (h : Live.Ready w e (normalized a))
    (svc : Nmi.LiveServiced w e a (j.postCpu i e a) c o) :
    fixedPart (normalized c).cpu = fixedPart (normalized a).cpu := by
  have clr : clearResumeFlag c.cpu = c.cpu :=
    congrArg Prod.snd (setRF_zero_run c.cpu (Cursor.flags h svc).2)
  change fixedPart (clearRep (clearResumeFlag c.cpu)) = _
  rw [clr,svc.cpu]
  rfl

theorem Cursor.context (h : Cursor j i a) (pre : Live.Ready w e (normalized a))
    (svc : Nmi.LiveServiced w e a (j.postCpu i e a) c o) :
    Nmi.ContextAt e (normalized c) := by
  have hw := pre.cpu.world
  apply Nmi.Context.transfer (s := input e (normalized a)) (t := input e (normalized c))
    pre.context (Cursor.fixed pre svc)
  · exact ((h.frame e).mono fun _ hp hit => (separated hit hw).2.2.2.2.1 hp).trans
      ((svc.region hw).mono fun _ hp => .inr (.inl hp))
  · apply (Nmi.Context.backed pre.context).frame
    exact ((h.frame e).mono fun _ hp hit => (separated hit hw).2.2.2.2.2 hp).trans
      ((svc.region hw).mono fun _ hp => .inr (.inr hp))

theorem Cursor.ready (h : Cursor j i a) (pre : Live.Ready w e (normalized a))
    (svc : Nmi.LiveServiced w e a (j.postCpu i e a) c o) :
    Live.Ready w e (normalized c) := by
  have hw := pre.cpu.world
  have eq := Cursor.fixed pre svc
  have ev : (normalized c).cpu.Current_Event = (normalized a).cpu.Current_Event :=
    congrArg (·.Current_Event) eq
  have fi : interruptFlag (normalized c).cpu = interruptFlag (normalized a).cpu :=
    extractLsb'_rflags_of_fixedPart eq 9 (by decide) (by decide) (by decide)
  refine ⟨⟨hw,pre.cpu.code.frame ((h.fixedFrame svc hw).mono fun _ hp => .inl hp),
    svc.present hw ?_,?_,?_,Eq.trans (congrArg (fun x => x.AET_EVENT_CTRL.ENABLE) eq) pre.cpu.aet,
    fi.trans pre.cpu.masked,Eq.trans (congrArg (fun x => x.Event_Blocked.NMI_BLOCKED) eq) pre.cpu.free,
    Eq.trans (congrArg (·.VMX_Operation_Mode) eq) pre.cpu.vmx,?_⟩,
    h.context pre svc,⟨svc.precise.dma,svc.precise.ready⟩,svc.dma pre.dma,svc.bar pre.bar⟩
  · rw [h.store,bus_store_ram]
    exact fun p hp => memStore_isSome _ _ _ _ (pre.cpu.present p hp)
  · intro tick
    exact EntryCore.transfer (inst := mkStepBindings e.staticBindings tick) (t := input e (normalized c))
      (pre.cpu.atTime tick) eq (h.tables (c := c) svc hw)
  · exact executionReady_of_fixedPart pre.cpu.run
      (congrArg (fun s => {s with Current_Event := Asynchronous_Event_Type.No_Event}) eq)
  · rw [ev]
    exact pre.cpu.event

theorem Cursor.ordinary (h : Cursor j i b) (pre : Live.Ready w e (normalized b))
    (clear : ¬ Resume.Pending (raiseSignal (sig k) b)) :
    ∃ c o, Edge e sig k b c o ∧ Live.Tracked w e sig k b c o ∧ Live.Ready w e (normalized c) ∧
      Nmi.LiveServiced w e (raiseSignal (sig k) b) (j.postCpu i e (raiseSignal (sig k) b)) c o ∧
      Resume.Carries sig k b c := by
  let a := raiseSignal (sig k) b
  have ha : Live.Ready w e (normalized a) := by
    rw [show normalized a = _ from normalize_raise b (sig k)]
    exact pre.raise _
  have cur := h.raise (sig k)
  have svc := cur.service ha clear
  have post := cur.ready ha svc
  have edge : Edge e sig k b (complete e a (j.postCpu i e a)).1
      (complete e a (j.postCpu i e a)).2 := svc.exactStep
  have ev : (complete e a (j.postCpu i e a)).1.cpu.Current_Event = a.cpu.Current_Event :=
    congrArg (·.Current_Event) (Cursor.fixed ha svc)
  refine ⟨_,_,edge,⟨svc.safe,svc.privateStep,svc.noMmio,svc.quiet,svc.uart,?_,svc.precise,
    edge.timing.2.2.1,?_⟩,post,svc,fun pending => ev.symm.trans pending⟩
  · rw [← (raised_fields (sig k) b).2.2.2.2.1]
    exact cur.fixedFrame svc pre.cpu.world
  · intro del
    exact Bool.noConfusion (post.cpu.free.symm.trans del.2)

end Kernel.Proofs.Direct.EntryRestore.Rep.Wipe
