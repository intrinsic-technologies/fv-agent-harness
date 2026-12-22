import Kernel.Proofs.ProcessFilesReply
import Kernel.Proofs.SlotClosePlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (ScheduledAnswer IssuedCall raxCell rax_field rax_nat rax_inside)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits LeafCert Leaf Widen)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d : PlatformState} {i : Fin 16} {j t l n : Nat} {ip r : Addr} {x y : View}
  {P : Addr → Prop}

theorem savedResult {s : TraceStates} (ans : ScheduledAnswer w e s j i r d)
    (mt : Matches x (view c)) (endView : Matches y (view d))
    (changeRam : y.ram = memStore x.ram (raxCell i) x.regs[0]) :
    r = c.cpu.GPR[0] := by
  have word : memLoad (view d).ram (raxCell i) 64 = r := by
    rw [rax_field]; exact ans.answer.words.result.read
  have mem := endView.mem.load (n := 64) ((rax_inside i).mono fun _ hp => hp.input)
  change r = (view c).regs[0]
  rw [← word,mem,changeRam,read_back _ _ _ (by decide) (by decide),mt.regs]

theorem replyFrame (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (steps : Span e sig (SlotModel.KernelChecked w e sig) t c l d)
    (mt : Matches x (view c)) (endView : Matches y (view d))
    (changeRam : y.ram = memStore x.ram (raxCell i) r) :
    Frame (UserState.Reads i) c.cpu.external d.cpu.external := by
  refine SlotModel.ProcessRun.fork_low_reads he hw steps ?_ i
  intro p hp
  have wp := endView.mem p (Inputs.tables hp)
  rw [changeRam] at wp
  have mem : Frame BootPT.area x.ram (memStore x.ram (raxCell i) r) := by
    have := rax_nat i
    refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
    intro q hq lo hi
    unfold BootPT.area at hq
    omega
  exact wp.trans ((mem p hp).trans (mt.mem p (Inputs.tables hp)).symm)

theorem alteredReady (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (app : ProcessView.Files.Applied (traceWith e sig b) j t) {m : Nat}
    (after : t < m) (le : m ≤ l)
    (post : RunGuardCold.Altered.Post w e sig b j i ip r 1 m d)
    (res : Assembly.Slice.UserResources w d)
    (steps : Span e sig (SlotModel.KernelChecked w e sig) t (traceWith e sig b t) m d)
    (mt : Matches x (view (traceWith e sig b t))) (endView : Matches y (view d))
    (changeRam : y.ram = memStore x.ram (raxCell i) x.regs[0]) :
    FileAnswer w e sig b i j l := by
  have chk := (ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1
  have pk : RunGuardCold.Altered.Pick w e sig b j n i ip r 1 m d :=
    ⟨ent.here,ent.src,chk,call,post⟩
  have eq := savedResult post.answer mt endView changeRam
  have reads := replyFrame call.env post.answer.selected.ready.world steps mt endView changeRam
  exact ⟨t,m,d,after,le,app,reads,eq ▸ post.answer,eq ▸ pk.ready (by decide) res⟩

end Kernel.Proofs.Direct.ProcessFiles
