import Kernel.Proofs.ProcessPipeCallArguments
import Kernel.Proofs.ProcessSwitchWake
import Kernel.Proofs.SysTransitionWriteParkReturn

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.RunGuardCold (ParkHandler ParkOutside)
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot retrySp)
open Kernel.Proofs.Direct.SlotModel.SysTransition (procWord)
open Kernel.Proofs.Direct.ProcessSwitch (SavedIssue)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a x : PlatformState}
  {j k t first n : Nat} {s : TraceStates} {i : Fin 16} {p : ProcessView.Rings.Pipe}
  {ip ret sp : Addr} {wr idle flag : Bool} {u : Option (Fin 16)}
  {v y z : View} {m r : Ram}

theorem freshArguments (origin : SlotModel.SysTransition.Origin s j i ip v)
    (fresh : SlotModel.SysTransition.Fresh i v y)
    (call : SlotModel.SysTransition.Handler y (regRax (s j).cpu).toNat ret z)
    (matchView : Matches z (view a)) : Arguments s j (view a) := by
  obtain ⟨_,fd,buf,len,_⟩ := fresh.user _ origin.regs
  obtain ⟨_,fd',buf',len',_⟩ := call.args 0
  constructor <;> rw [matchView.regs]
  · exact fd'.trans fd
  · exact buf'.trans buf
  · exact len'.trans len

omit [Kernel.Proofs.NetworkConfig] in
theorem selectedFrame (fr : FsRun.SameChannels m r) {fd : Addr}
    (h : selected m i fd p wr) : selected r i fd p wr := by
  obtain ⟨d,o,num,slot,tag,obj⟩ := h
  refine ⟨d,o,num,?_,?_,?_⟩
  · rw [FsRun.slot_read,FsRun.fd_low,← fr.fd,← FsRun.fd_low,← FsRun.slot_read]
    exact slot
  · apply BitVec.eq_of_toNat_eq
    rw [(fields r o).1,← fr.kind o,← (fields m o).1,tag]
  · rw [(fields r o).2,← fr.obj o,← (fields m o).2,obj]

theorem retryArguments
    (saved : SavedIssue w e sig b j (roundSlot first n) ip
      (regRax (traceWith e sig b j).cpu) 2 x)
    (h : ParkHandler w e sig b u ret idle first n flag k x t a) :
    let i := roundSlot first n
    let s := traceWith e sig b
    ProcessView.Call pin s i j ∧ procWord i x.cpu.external 14 = (s j).cpu.GPR[0] ∧
    Arguments s j (view a) ∧ ProcessView.pid s t i = ProcessView.pid s j i ∧
    FsRun.SameChannels x.cpu.external a.cpu.external := by
  have fr : Frame ParkOutside x.cpu.external a.cpu.external :=
    h.outside.mono fun _ hp => ParkOutside.dispatch idle hp
  have after : SavedIssue w e sig b j (roundSlot first n) ip
      (regRax (traceWith e sig b j).cpu) 2 a :=
    saved.held (ParkOutside.peer fr _).held
  obtain ⟨_,_,dx,_,si,di,_⟩ :=
    Direct.SysTransition.saved_arguments (traceWith e sig b j).cpu ip
  have regs := saved.issue.origin.regs
  have fd := (saved.words 9 (by decide)).read
  have buf := (saved.words 10 (by decide)).read
  have len := (saved.words 11 (by decide)).read
  rw [regs] at fd buf len
  refine ⟨saved.issue.origin.entered,(saved.words 14 (by decide)).read,
    ⟨h.atHandler.first.trans (fd.trans di),h.atHandler.second.trans (buf.trans si),
      h.atHandler.third.trans (len.trans dx)⟩,?_,
    FsRun.TableBytes.channels ((ParkOutside.records fr).mono fun _ hp => hp.records)⟩
  dsimp only [ProcessView.pid]
  rw [h.facts.actual]
  exact after.pid

omit [Kernel.Proofs.NetworkConfig] in
theorem writePath (src : SlotModel.DwordCompare.Write.Source w i sp ret v)
    (sel : selected v.ram i v.regs[6] p true) :
    SlotModel.DwordCompare.Write.PipePath i (sp+80) ret v (row p) := by
  refine ⟨src.call,sel,?_⟩
  obtain ⟨d,o,_,slot,kind,obj⟩ := sel
  obtain ⟨q,eq,bound⟩ := SlotModel.DwordCompare.Write.activePipe
    src.tables.files src.tables.balanced src.tables.ends slot kind
  have same : q = row p := Fin.ext (eq.symm.trans obj)
  rw [← same]
  exact bound

omit [Kernel.Proofs.NetworkConfig] in
theorem readSelected :
    selected v.ram i v.regs[6] p false ↔
      ∃ o, SlotModel.SysRead.Used i v o ∧ SlotModel.SysRead.tag v.ram o = 3 ∧
        (SlotModel.SysRead.object v.ram o).toNat = (row p).val := by
  constructor
  · rintro ⟨d,o,fd,slot,tag,obj⟩
    exact ⟨o,⟨d,fd,(SlotModel.DwordCompare.Write.slotValue v.ram i d).trans slot⟩,tag,obj⟩
  · rintro ⟨o,⟨d,fd,slot⟩,tag,obj⟩
    exact ⟨d,o,fd,(SlotModel.DwordCompare.Write.slotValue v.ram i d).symm.trans slot,tag,obj⟩

end Kernel.Proofs.Direct.ProcessPipeCall
