import Kernel.Proofs.FxStateTransfer
import Kernel.Proofs.FxStateJournal
import Kernel.Proofs.FxStatePlatform
import Kernel.Proofs.FxStateReplay

namespace Kernel.Proofs.Direct.FxState
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout
open Kernel.Spec.Statement
open scoped X86.Machine.Hardware Schedule.SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 330000
set_option backward.isDefEq.lazyWhnfCore false

def saveRam (s : BusCpu) (i : Fin 16) : Ram → Ram := Save.ram (Save.writes i s)
def saveJournal (s : BusCpu) (i : Fin 16) := Save.journal (Save.writes i s)
def saveStart (s : BusCpu) := probe (probe (transferInput s 4))

def saveResult (s : BusCpu) (i : Fin 16) : BusCpu :=
  finishStep (finishDecoded false (Save.effects (saveStart s) (Save.writes i s)))

theorem saveRam_keep (s : BusCpu) (i : Fin 16) (m : Ram) :
    Frame (fun p => ¬Save.region i p) m (saveRam s i m) := Save.frame i s m

theorem saveRam_pair (s : BusCpu) (i : Fin 16) {m n : Ram} {P : Addr → Prop}
    (h : Frame P m n) : Frame P (saveRam s i m) (saveRam s i n) := Save.preserves h _

theorem saveJournal_dest (s : BusCpu) (i : Fin 16) {p : Addr} {b : UInt8}
    (h : (p,b) ∈ saveJournal s i) : Save.region i p := Save.dest i s h

private theorem saveEffects_perturb (s : BusCpu) (ds : List Write) (st : UInt8)
    (m : Ram) (older : Events) :
    Save.effects (UserInstr.perturb s st m older) ds =
      UserInstr.perturb (Save.effects s ds) st (Save.ram ds m) older := by
  simp only [Save.effects,UserInstr.perturb,UserInstr.swap,List.append_assoc]

theorem saveResult_perturb (s : BusCpu) (i : Fin 16) (st : UInt8) (m : Ram) (older : Events) :
    saveResult (UserInstr.perturb s st m older) i =
      UserInstr.perturb (saveResult s i) st (saveRam s i m) older := by
  have ws : Save.writes i (UserInstr.perturb s st m older) = Save.writes i s := by
    unfold Save.writes
    exact congrArg (fun f => (Runtime.intRange 0 35).map f) (funext fun _ => rfl)
  have a : saveStart (UserInstr.perturb s st m older) = UserInstr.perturb (saveStart s) st m older := rfl
  unfold saveResult
  rw [ws,a,saveEffects_perturb]
  rfl

structure Saved (s t : BusCpu) (i : Fin 16) : Prop where
  fixed : fixedPart t = fixedPart s
  pc : t.RIP = 0x2074b4
  regs : t.GPR = s.GPR
  flags : t.RFLAGS = s.RFLAGS
  port : NoPort s.traceEventsRev t.traceEventsRev
  ram : t.external.ram = saveRam s i s.external.ram
  frame : Frame (fun p => ¬Save.region i p) s.external.ram t.external.ram
  status : t.external.status = s.external.status
  uart : t.external.writesRev = s.external.writesRev
  stores : t.external.storesRev = (saveJournal s i).reverse ++ s.external.storesRev
  mxcsr : t.MXCSR = s.MXCSR
  image : memLoad t.external.ram (slot i + 24) 32 = s.MXCSR

theorem save_post (s : BusCpu) (i : Fin 16) (q : IRQ.Quiet s) (pc : s.RIP = 0x2074b0) :
    Saved s (saveResult s i) i := by
  have fixed := finish_fixed (Save.effects (saveStart s) (Save.writes i s)) q.repeatClear
  refine ⟨fixed.trans rfl,?_,rfl,rfl,⟨Save.kinds (Save.writes i s),rfl⟩,rfl,
    Save.frame i s s.external.ram,rfl,rfl,rfl,rfl,Save.mxcsr i s s.external.ram⟩
  change (if !false && !false && !s.«MSRLIST::In_Process» then BitVec.add s.RIP 4#64 else s.RIP) = _
  rw [q.msr,pc]
  rfl

variable [inst : Bindings] {s : BusCpu} {seg : Segment}

theorem save_input (h : Schedule.Input s) (i : Fin 16) (post : Saved s (saveResult s i) i) :
    Schedule.Input (saveResult s i) := by
  have a := h.armed.cpu
  have q := h.armed.ready
  have pages := post.frame.mono (Q := BootPT.area) (fun _ => Save.region_tables i)
  have code := post.frame.mono (Q := imm)
    (fun _ hp hr => Workspace.code hp (Save.region_workspace i hr))
  refine ⟨⟨⟨a.cs,a.efer,a.cr4,a.debug,a.aet⟩,
    ⟨?_,q.active,q.sti,q.movss,q.singleStep,q.taskSwitch,q.breakpoint,q.busLock,
      q.tf,q.rf,rfl,q.msr⟩,
    h.armed.features.of_sameControls (SameControls.of_fixedPart post.fixed),
    h.core.transfer post.fixed pages⟩,h.code.frame code, Save.present h.present (Save.writes i s)⟩
  exact q.event

theorem fxsave64_run (ready : Save.Ready s seg) (i : Fin 16)
    (env : Save.Canonical inst Uart.Bus) :
    (Instructions.Operations.FXSAVE true seg (slot i) 64).run s =
      (.ok (),Save.effects (probe (probe s)) (Save.writes i (probe (probe s)))) := by
  have mapping : Mapping s seg (slot i) := by
    refine ⟨ready.core,ready.flat,?_⟩
    intro d n fits
    have part := slot_part i d n fits
    exact ⟨part.1,part.2.1,fun j hj => ready.present _ (.inl (part.byte j hj))⟩
  have osfx : s.CR4.extractLsb' 9 1 = 1 := by rw [ready.core.machine.cr4]; rfl
  have next : Save.Ready (probe (probe s)) seg :=
    ⟨ready.core.transfer_eq rfl rfl,ready.present,ready.flat⟩
  unfold Instructions.Operations.FXSAVE
  spec_bind_rfl
  refine (specM_bind_run _ _ (Save.plan_run mapping (slot_bounds i).2.2 env osfx)).trans ?_
  exact (Save.transfer_run next s ready.core.priv i).trans
    (congrArg (fun t => (Except.ok (),t)) (Save.execute i (probe (probe s))))

theorem save_step (h : Schedule.Input s) (pc : s.RIP = 0x2074b0)
    (i : Fin 16) (src : s.GPR[7] = slot i) (env : Save.Canonical inst Uart.Bus) :
    X86.Machine.step s = some (.next (saveResult s i)) := by
  have core := h.core
  have ready : Save.Ready (transferInput s 4) (nullDataSegment s.DS) :=
    ⟨core.transfer_eq rfl rfl,h.present,SegAccess.nullData _ (core.seg false).1 (core.seg false).2⟩
  have run := fxsave64_run ready i env
  have ws : Save.writes i (saveStart s) = Save.writes i s := by
    unfold Save.writes
    exact congrArg (fun f => (Runtime.intRange 0 35).map f) (funext fun _ => rfl)
  change (Instructions.Operations.FXSAVE true (nullDataSegment s.DS) (slot i) 64).run
    (transferInput s 4) = (.ok (),Save.effects (saveStart s) (Save.writes i (saveStart s))) at run
  rw [ws,← src] at run
  exact IRQ.Library.Kernel.Proofs.Direct.FxState.ctx_fp_step_of_transfer
    0x2074b0 s _ false pc h.armed (by rw [core.machine.cr0]; rfl)
    (by rw [core.machine.cr0]; rfl) (fun _ => Save.fxsr core.machine.env s)
    (save_code.fetch h.code) (show 0x2074b0 + 4 ≤ 2^30 by decide) run
    (in64BitMode_of_flatCode64 h.armed.cpu.cs h.armed.cpu.efer.lma)

end Kernel.Proofs.Direct.FxState
