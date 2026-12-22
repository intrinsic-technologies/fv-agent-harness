import Kernel.Proofs.ProcessSetupVectorSpec
import Kernel.Proofs.ProcessFilesInitialFrame
import Kernel.Proofs.ProcessSwitchStored
import Kernel.Proofs.FsRunReply

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSetup
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.SysTransition (stateCell state_field raxCell rax_field procWord)
open SlotModel.Schedule (ParkedBytes HeldBytes)
open ProcessSwitch (byUser)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
set_option pp.structureInstances false

theorem dispatchTables : DispatchTables := by
  intro w e sig b j i ip k a h x y nr ent fresh hd mt
  exact (ent.frame.mono fun _ hp => hp.records.input).trans
    ((Fresh.toEntry fresh hd mt).mono fun _ hp => ⟨hp.records.input,hp.call i⟩)

namespace Vector
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {j t l : Nat} {i : Fin 16}

omit [Kernel.Proofs.NetworkConfig] in
theorem replyTables {z : View} {d : PlatformState}
    (ram : z.ram = memStore (view c).ram (raxCell i) (view c).regs[0])
    (mt : Matches z (view d)) :
    Frame FsRun.TableBytes c.cpu.external d.cpu.external := by
  refine Frame.trans (m' := z.ram) ?_ (mt.mem.mono fun _ hp => hp.records.input)
  rw [ram]
  have := SlotModel.SysTransition.rax_nat i
  refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
  intro p hp lo hi
  have := hp.away i
  omega

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let some (.thmInfo th) := env.find? ``Fresh.VisitWrite.answerFilter
    | throwError "Missing fresh write reply"
  let some (.thmInfo fr) := env.find? ``Fresh.VisitWrite.replyFilter
    | throwError "Missing reply frame"
  let region := fr.type.getForallBody.getAppArgs[0]!
  let changeFrame := fun (e : Expr) => e.replace fun t =>
    if t.isConstOf ``Fresh.VisitWrite.replyFilter then some (mkConst ``replyTables)
    else if t == region then some (mkConst ``FsRun.TableBytes)
    else none
  let type := changeFrame th.type
  if type == th.type then throwError "The expected filter frame was absent"
  liftCoreM (addDecl (.thmDecl {
    name := `Kernel.Proofs.Direct.ProcessSetup.Vector.answerTables
    type
    value := changeFrame th.value
    levelParams := th.levelParams }))

theorem blocked (p : Blocked.Ready w e sig b 0 j t c)
    (init : ProcessFiles.Initial c.cpu.external)
    (peer : Frame (ParkedBytes 1) (traceWith e sig b j).cpu.external c.cpu.external)
    (lo : j < t) (hi : t ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ServiceCut w e sig b j l := by
  have run : memLoad c.cpu.external (stateCell 0) 32 = 1 := by
    rw [state_field]
    exact p.runnable
  have nr : memLoad c.cpu.external (raxCell 0) 64 ≠ 6 := by
    rw [rax_field]
    change procWord 0 c.cpu.external 14 ≠ 6
    rw [p.retry.ax]
    intro six
    have el := p.retry.eligible
    rw [six] at el
    revert el
    unfold Assembly.Slice.RetryNumber
    decide
  have plan := Fresh.VisitWrite.blockPlan (sig := sig) (l := t) p.boot.2.1 p.selected p.reply
    p.ret run p.block nr
  obtain ⟨m,d,tm,ml,path,_,sel,kept,data,store⟩ := byUser plan
    (fun s => s.raw.kernel.priv.1) p.actual p.covered hi user
  have raw := path.map (Q := Blocked.Tick w e sig) fun _ _ _ _ _ s => s.raw
  have mx := raw.fold (fun _ z => z.cpu.MXCSR = c.cpu.MXCSR) rfl
    fun _ _ _ _ prev _ hit => hit.mxcsr.trans prev
  have fr := Blocked.blockOutside store.stored
  have other := (ParkWake.other fr (by decide : (1 : Fin 16) ≠ 0)).held
  exact ⟨m,d,by omega,ml,init.metadata ((ParkWake.tables fr).mono fun _ hp => .inl hp),
    peer.trans (other.mono fun _ hp => HeldBytes.ofParked hp),
    .inr (.inl (Blocked.scanBlocked p.waitingScan raw sel kept data mx store
      p.runnable p.saved p.retry))⟩

end Vector

theorem serviceNonblocking : ServiceNonblocking := by
  intro w e sig b k j l n ip t c src call rp value init actual long hi
  have entry := src.entry
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  have ans := Vector.answerTables call.env entry.here entry.src chk call rp (cost := 1) long value
  obtain ⟨m,d,lo,upper,_,_,pick,res,fr,post⟩ :=
    byUser ans (fun s => s.1.1.kernel.priv.1) actual (src.covered.mono hi) hi src.user.1
  exact ⟨m,d,by omega,upper,init.metadata (post.mono fun _ hp => .inl hp),
    (Fresh.FreshKeep.held fr (by decide : (1 : Fin 16) ≠ 0)).mono
      fun _ hp => HeldBytes.ofParked hp,
    .inl ⟨_,pick.ready (by decide) res⟩⟩

theorem serviceReply : ServiceReply := by
  intro w e sig b k j l n ip cost src call eligible pos plan
  have entry := src.entry
  obtain ⟨t,c,long,hi,_,actual,rp,init⟩ :=
    byUser plan (fun step => step.priv) rfl entry.here.covered src.lt src.user.1
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  by_cases block : (view c).regs[0] = KernelObjects.Dispatch.kBlock
  · have ready := rp.blocked entry.here entry.src chk call pos long eligible block
    obtain ⟨_,_,_,ent,_,_,keep,_⟩ := rp.route
    have fr : Frame (Fresh.FreshKeep 0) (traceWith e sig b j).cpu.external c.cpu.external :=
      (ent.frame.mono fun _ hp => hp.1).trans keep
    refine Vector.blocked ready init ?_ (by omega) hi src.user.1
    exact (Fresh.FreshKeep.held fr (by decide : (1 : Fin 16) ≠ 0)).mono
      fun _ hp => HeldBytes.ofParked hp
  exact serviceNonblocking src call rp block init actual (by omega) hi

end Kernel.Proofs.Direct.ProcessSetup
