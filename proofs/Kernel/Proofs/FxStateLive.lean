import Kernel.Proofs.FxStateService

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FxState
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware Schedule.SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
set_option backward.isDefEq.lazyWhnfCore false

structure LiveResult (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (b c : PlatformState) (o : StepObs) : Prop where
  edge : Edge e sig k b c o
  tracked : Live.Tracked w e sig k b c o
  ready : SlotModel.Ready w e c
  carry : Resume.Carries sig k b c
  kept : SlotModel.Kept b c
  segments : SlotModel.Segments b → SlotModel.Segments c
  regs : c.cpu.GPR = b.cpu.GPR
  flags : c.cpu.RFLAGS = b.cpu.RFLAGS

structure SaveLive (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (b c : PlatformState) (o : StepObs) (i : Fin 16) : Prop
    extends LiveResult w e sig k b c o where
  pc : c.cpu.RIP = 0x2074b4
  mxcsr : c.cpu.MXCSR = b.cpu.MXCSR
  image : memLoad c.cpu.external (slot i + 24) 32 = b.cpu.MXCSR
  region : Frame InterruptReplay.Region (saveRam (input e b) i b.cpu.external) c.cpu.external
  stores : storesAt e (raiseSignal (sig k) b) = saveJournal (input e b) i

structure RestoreLive (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (b c : PlatformState) (o : StepObs) (i : Fin 16) : Prop
    extends LiveResult w e sig k b c o where
  pc : c.cpu.RIP = 0x2074c4
  mxcsr : c.cpu.MXCSR = memLoad b.cpu.external (slot i + 24) 32
  valid : ValidMXCSR c.cpu.MXCSR
  frame : Frame InterruptReplay.Region b.cpu.external c.cpu.external
  stores : storesAt e (raiseSignal (sig k) b) = []

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b c : PlatformState} {o : StepObs} {t : BusCpu} {i : Fin 16}

theorem SaveLive.frame (r : SaveLive w e sig k b c o i) :
    Frame (fun p => InterruptReplay.Region p ∧ ¬Save.region i p) b.cpu.external c.cpu.external :=
  fun p hp => (r.region p hp.1).trans (saveRam_keep (input e b) i b.cpu.external p hp.2)

theorem Issued.retire (f : Issued e (raiseSignal (sig k) b) t)
    (h : SlotModel.Ready w e b)
    (svc : Nmi.LiveServiced w e (raiseSignal (sig k) b) t c o) :
    LiveResult w e sig k b c o := by
  obtain ⟨ready,kept,segments⟩ := f.ready (h.raise (sig k)) svc
  have edge : Edge e sig k b c o := svc.exactStep
  have ev : c.cpu.Current_Event = (raiseSignal (sig k) b).cpu.Current_Event :=
    (congrArg (·.Current_Event) svc.cpu).trans (congrArg (·.Current_Event) f.fixed)
  have arg : (raiseSignal (sig k) b).cpu.GPR = b.cpu.GPR := congrArg View.regs (view_raise (sig k) b)
  have flags : (raiseSignal (sig k) b).cpu.RFLAGS = b.cpu.RFLAGS :=
    congrArg View.flags (view_raise (sig k) b)
  refine ⟨edge,⟨svc.safe,svc.privateStep,svc.noMmio,svc.quiet,svc.uart,?_,svc.precise,
    edge.timing.2.2.1,?_⟩,ready,fun pending => ev.symm.trans pending,
    (SlotModel.Kept.raise b (sig k)).trans kept,fun seg => segments (seg.raise (sig k)),
    (congrArg (·.GPR) svc.cpu).trans (f.regs.trans arg),
    (congrArg (·.RFLAGS) svc.cpu).trans (f.flags.trans flags)⟩
  · rw [← (raised_fields (sig k) b).2.2.2.2.1]
    exact svc.fixedFrame h.world (f.frame.mono fun _ => SlotModel.Workspace.fixed h.world)
  · intro del
    exact Bool.noConfusion (ready.free.symm.trans del.2)

omit [Kernel.Proofs.NetworkConfig] in
private theorem raised_writes (x : Option AsyncSignal) (b : PlatformState) (e : PlatformEnv)
    (i : Fin 16) :
    Save.writes i (input e (raiseSignal x b)) = Save.writes i (input e b) := by
  unfold Save.writes
  rcases x with _ | (_ | _) <;>
    exact congrArg (fun f => (Runtime.intRange 0 35).map f) (funext fun _ => rfl)

omit [Kernel.Proofs.NetworkConfig] in
private theorem raised_mxcsr (x : Option AsyncSignal) (b : PlatformState) :
    (raiseSignal x b).cpu.MXCSR = b.cpu.MXCSR := by
  rcases x with _ | (_ | _) <;> rfl

private theorem saved_live (h : SlotModel.Ready w e b)
    (f : Issued e (raiseSignal (sig k) b) t)
    (post : Saved (input e (raiseSignal (sig k) b)) t i)
    (svc : Nmi.LiveServiced w e (raiseSignal (sig k) b) t c o) :
    SaveLive w e sig k b c o i := by
  have hw := raised_writes (sig k) b e i
  have mx := raised_mxcsr (sig k) b
  have fr := svc.region h.world
  have image : Frame (Save.region i) t.external.ram c.cpu.external :=
    fr.mono (fun _ hp => .inl (.inr (.inr (.inl (Save.region_workspace i hp)))))
  have loaded : memLoad c.cpu.external (slot i + 24) 32 = memLoad t.external.ram (slot i + 24) 32 :=
    image.load (Save.region_part i 24 4 (by decide))
  refine ⟨f.retire h svc,(congrArg (·.RIP) svc.cpu).trans post.pc,
    (congrArg (·.MXCSR) svc.cpu).trans (post.mxcsr.trans mx),loaded.trans (post.image.trans mx),?_,?_⟩
  · rw [post.ram] at fr
    change Frame _ (saveRam (input e (raiseSignal (sig k) b)) i
      (raiseSignal (sig k) b).cpu.external) _ at fr
    unfold saveRam at fr ⊢
    rw [hw,(raised_fields (sig k) b).2.2.2.2.1] at fr
    exact fr
  · rw [f.uniform.1.stores,post.stores]
    change ((saveJournal (input e (raiseSignal (sig k) b)) i).reverse ++ []).reverse = _
    simp only [List.append_nil,List.reverse_reverse,saveJournal,hw]

theorem save_live (h : SlotModel.Ready w e b) (clear : ¬Resume.Pending (raiseSignal (sig k) b))
    (he : EnvValid c6iMetalLayout e) (pc : b.cpu.RIP = 0x2074b0)
    (i : Fin 16) (src : b.cpu.GPR[7] = slot i) :
    ∃ c o, SaveLive w e sig k b c o i := by
  let a := raiseSignal (sig k) b
  letI : Bindings := bindAt e a
  have ha := h.raise (sig k)
  have cpu := ha.cpuInput clear
  have loc := (raised_fields (sig k) b).2.2.2.2.2.1.trans pc
  have arg : a.cpu.GPR = b.cpu.GPR := congrArg View.regs (view_raise (sig k) b)
  have source : a.cpu.GPR[7] = slot i := by rw [arg,src]
  have f := save_issued cpu loc i source (Save.canonical he a)
  have post := save_post (input e a) i cpu.armed.ready loc
  exact ⟨_,_,saved_live h f post (f.service ha)⟩

theorem restore_live (h : SlotModel.Ready w e b) (clear : ¬Resume.Pending (raiseSignal (sig k) b))
    (pc : b.cpu.RIP = 0x2074c0) (i : Fin 16) (src : b.cpu.GPR[7] = slot i)
    (image : ValidSlot b.cpu.external i) :
    ∃ c o, RestoreLive w e sig k b c o i := by
  let a := raiseSignal (sig k) b
  letI : Bindings := bindAt e a
  have ha := h.raise (sig k)
  have cpu := ha.cpuInput clear
  have mem : a.cpu.external = b.cpu.external := (raised_fields (sig k) b).2.2.2.2.1
  have loc := (raised_fields (sig k) b).2.2.2.2.2.1.trans pc
  have arg : a.cpu.GPR = b.cpu.GPR := congrArg View.regs (view_raise (sig k) b)
  have source : a.cpu.GPR[7] = slot i := by rw [arg,src]
  have valid : ValidSlot a.cpu.external i := mem.symm ▸ image
  have f := restore_issued cpu loc i source valid
  obtain ⟨_,_,post,mx,val⟩ := restore_slot cpu loc i source valid
  have svc := f.service ha
  have fr := svc.region h.world
  have bus : (slotResult (input e a) i).external = (input e a).external := post.bus
  rw [bus] at fr
  refine ⟨_,_,f.retire h svc,(congrArg (·.RIP) svc.cpu).trans post.pc,?_,?_,?_,
    InterruptReplay.leave_stores f.uniform.1 bus⟩
  · rw [← mem]
    exact (congrArg (·.MXCSR) svc.cpu).trans mx
  · exact val
  · rw [← mem]
    exact fr

end Kernel.Proofs.Direct.FxState
