import Kernel.Proofs.ProcessSwitchImageFdPlan
import Kernel.Proofs.UserImageRunTransfer

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch.Fd
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits OrdinaryCall)
open SlotModel.SysTransition (IssuedCall)
open SlotModel.FsRun.FamilyFiles (OutStep fdContext)
open SlotModel.FsRun.FamilyFiles.FstatVisit
open RunGuardCold.Fresh (FreshKeep FreshKeepW finishAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {j k n : Nat} {i v : Fin 16} {ip : Addr} {o : StepObs}

def StatTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) : Check := fun t x y obs =>
  OrdinaryCall w e sig t x y obs ∨ FstatV w e sig i b t x y obs

theorem StatTick.priv (hw : valid w) (h : StatTick w e sig b i k a c o) :
    a.cpu.CPL = 0 :=
  h.elim (fun s => (ordinaryCpu hw s).priv) fun s => (bodyCpu hw (liftV s)).priv

theorem outRegion (hw : valid w) (ne : v ≠ i) (h : OutStep w e sig i k a c o) :
    Frame (Region v) a.cpu.external c.cpu.external := by
  have tr := h.1.1.1
  have avoid : SlotModel.SysTransition.StoresAvoid (c6iMetalLayout.slotRange v).contains
      e sig k a := by
    intro p x mem hp
    have safe := SlotModel.NanoTime.slot_outside hw v p hp
    exact UserImage.slot_outside ne hp (tr.trace.journal mem safe.2 safe.1.1).2
  obtain ⟨_,ret,cpu⟩ := RunService.cpu_frame tr.replays avoid
  have fr := cpu.trans (device_frame_on tr.edge ret tr.trace.dma
    (SlotModel.SysTransition.trace_bar tr.trace) fun _ hp nic =>
      RunSecurity.nic_outside_slot hw nic v hp)
  rintro p (slot | desc)
  · exact fr p slot
  exact tr.descriptors.fields p desc

theorem statRegion (hw : valid w) (ne : v ≠ i) (h : FstatV w e sig i b k a c o) :
    Frame (Region v) a.cpu.external c.cpu.external := by
  rcases h.1 with leaf | out
  · exact dispatch hw (.inr leaf.1.1.kernel) v
  exact outRegion hw ne out.1

theorem stat (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 7) :
    Plan w e sig b j i (StatTick w e sig b i) := by
  have ev := handlerEntry entry
  have hw := entry.here.boot.1
  by_cases bad : Assembly.Slice.FamilyFiles.FstatBad (traceWith e sig b) j i
  · obtain ⟨m,pos,path⟩ := fstatBadFramed call nr bad
    refine ⟨m,(path.history.map (Q := StatTick w e sig b i)
      fun _ _ _ _ _ s => .inl (.inl s)).weaken ?_⟩
    rintro l d ⟨_,lo,out⟩
    have ready := Assembly.Slice.FamilyFiles.visitReady ev.here ev.src ev.log pos out.history lo out
    have keep : Frame (FreshKeepW i) (traceWith e sig b j).cpu.external d.cpu.external :=
      out.frame.mono fun _ hp => keepW_files hp
    exact stop entry ready (fun v ne => out.held v ne) (FreshKeepW.fx keep) fun v _ =>
      regionSpan out.history fun s => dispatch hw s.dispatch v
  have chk := (ev.log.user ev.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨_,front⟩ := entryPlanKeep ev call fun origin => routedFstat origin nr
  have first := front.history.map (Q := StatTick w e sig b i) fun _ _ _ _ _ s => .inl s.2
  refine (RunGuardCold.Cost.bindVariable (S := Stop w e sig b j i) first ?_).elim
    fun _ total => ⟨_,total⟩
  rintro l h ⟨_,lo,_,hm,k,a,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩
  have pc : (view h).pc = 0x202c00 := by rw [mt.pc,hd.pc,nr]; rfl
  have fd := fdContext ev.src call pre ent hist fresh hd mt rd kp bad
  obtain ⟨count,_,body⟩ := fstatBodyF (b := b) (l := l) fd (SlotModel.kernelHandler call.env)
    pc kc hm
  refine ⟨count+14,(body.history.map (Q := StatTick w e sig b i)
    fun _ _ _ _ _ s => .inr s).bind ?_⟩
  rintro t c ⟨mid,blo,out,_⟩
  have rp := finishAt ev.src call pre ent hist rd kp dk fresh hd mt out.1
  have ans := SlotModel.RandomRow.Replied.answerFramed (cost := 1) call.env ev.here ev.src
    chk call rp (by omega) out.2
  refine (ans.history.map (Q := StatTick w e sig b i)
    fun _ _ _ _ _ s => .inl (.inl (.inr s))).weaken ?_
  rintro u d ⟨tail,_,pick,res,fr⟩
  refine stop entry (pick.ready (by decide) res) (fun _ ne => FreshKeep.held fr ne)
    (FreshKeep.fx fr) ?_
  intro v ne
  have earlier := (regionSpan pre fun s => dispatch hw s.dispatch v).trans
    (regionSpan hist fun s => dispatch hw (.inr s.1.kernel) v)
  have copy := regionSpan mid fun s => statRegion hw ne s
  have reply := regionSpan tail fun s => dispatch hw (.inr s.1.1.1.request.kernel) v
  exact (earlier.trans copy).trans reply

end Kernel.Proofs.Direct.ProcessSwitch.Fd
