import Kernel.Proofs.ProcessSetupInitialService
import Kernel.Proofs.ProcessLaunchInitial
import Kernel.Proofs.ProcessFilesInitialFrame
import Kernel.Proofs.FsRunGetpid

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSetup
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.Schedule (stateWord scanFirst OutsideScan RoundEntry Tried RunAt skipWord
  modeAddr ParkedBytes)
open SlotModel.SysTransition (AtSchedule)
open SlotModel.FaultDispatch (idle_scan)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {u : Option (Fin 16)} {k j l t d : Nat}

structure ToolsPending (x : PlatformState) : Prop where
  ready : stateWord x.cpu.external 1 = 1
  mode : memLoad x.cpu.external (modeAddr 1) 32 = 1
  initial : ProcessFiles.Initial x.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
private theorem parkedRecords {p : Addr} (hp : ParkedBytes 1 p) : FsRun.Records p := by
  have bounds := hp.bounds
  unfold FsRun.Records
  omega

theorem ServiceAt.pending (h : ServiceAt w e sig b k j l) (init : ProcessFiles.Initial x.cpu.external)
    (fr : Frame (ParkedBytes 1) (traceWith e sig b j).cpu.external x.cpu.external) :
    ToolsPending x := by
  have wait := ProcessLaunch.firstWaiting h.boot h.first .tools (by decide)
  have all := (h.records.mono fun _ hp => parkedRecords hp).trans fr
  exact ⟨(all.load (n := 32) (ParkedBytes.state 1)).trans wait.ready,
    (all.load (n := 32) (ParkedBytes.mode 1)).trans wait.context.mode,init⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ToolsPending.records (p : ToolsPending x)
    (fr : Frame FsRun.Records x.cpu.external y.cpu.external) : ToolsPending y := by
  have hold := fr.mono (Q := ParkedBytes 1) fun _ hp => parkedRecords hp
  exact ⟨(hold.load (n := 32) (ParkedBytes.state 1)).trans p.ready,
    (hold.load (n := 32) (ParkedBytes.mode 1)).trans p.mode,
    p.initial.metadata (fr.mono fun _ hp => FsRun.TableBytes.records (.inl hp))⟩

def ToolsPicked (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k l : Nat) : Prop :=
  ∃ t, ∃ a : PlatformState, k ≤ t ∧ t ≤ l ∧ ToolsPending a ∧
    ∃ u ret, ParkFacts w e sig b u ret false t a ∧ ParkChoice 1 ret (view a)

theorem pickTools (h : ParkFacts w e sig b u 0x2070b2 false t x)
    (start : AtSchedule (view x))
    (run : RunAt (scanFirst x.cpu.external) 0 d 1 x.cpu.external)
    (pending : ToolsPending x) (kt : k ≤ t) (tl : t ≤ l)
    (user : (traceWith e sig b l).cpu.CPL = 3) : ToolsPicked w e sig b k l := by
  have plan := h.scanJournal (P := OutsideScan)
    (Q := Tried false (scanFirst x.cpu.external) 0 0x2070b2)
    (fun _ hp => idle_scan (ParkOutside.idle hp)) (fun _ hp => hp.1)
    (ScanLog.Checked.SlotModel.Schedule.try_round (RoundEntry.syscall start) rfl)
    (fun out mt => out.matched mt)
  obtain ⟨m,a,lo,hi,_,_,facts,fr,tried⟩ := ProcessSwitch.byUser plan
    (fun tick => tick.root.1.1.1.priv.1) h.actual h.covered tl user
  have pop := tried.picked (run.frame fr)
  have tail := facts.scanJournal (P := Inputs) (Q := ParkChoice 1 0x2070b2)
    (fun _ hp => hp.1) (fun _ hp => hp) (ScanLog.DirectProof.RunGuardCold.parkPopCert pop)
    (fun out mt => out.matched mt)
  obtain ⟨z,c,bound,last,_,_,after,keep,pick⟩ := ProcessSwitch.byUser tail
    (fun tick => tick.root.1.1.1.priv.1) facts.actual facts.covered hi user
  refine ⟨z,c,by omega,last,pending.records ?_,_,_,after,pick⟩
  exact (fr.mono fun _ hp => hp.scan).trans (keep.mono fun _ hp => hp.input)

theorem firstCandidate (h : ParkFacts w e sig b (some 0) 0x2070b2 false t x)
    (start : AtSchedule (view x)) (pending : ToolsPending x) (kt : k ≤ t) (tl : t ≤ l)
    (user : (traceWith e sig b l).cpu.CPL = 3) : ToolsPicked w e sig b k l := by
  refine pickTools (d := 0) h start ?_ pending kt tl user
  rw [scanFirst.slot (i := 0) h.root.cur]
  exact ⟨by decide,by decide,by decide,fun _ _ lt => absurd lt (Nat.not_lt_zero _),pending.ready⟩

theorem ServiceAt.picked (h : ServiceAt w e sig b k j l)
    (cut : ServiceCut w e sig b j l) : ToolsPicked w e sig b k l := by
  obtain ⟨t,a,jt,tl,init,fr,out⟩ := cut
  have pending := h.pending (x := a) init fr
  have kt := Nat.le_trans h.start (Nat.le_of_lt jt)
  rcases out with ⟨r,p⟩ | p | ⟨scan,start,skip⟩ | ⟨ret,facts,pick⟩
  · have facts := p.waitingScan.parkFacts (by
      intro v eq
      obtain rfl := Option.some.inj eq
      exact p.reply)
    exact firstCandidate facts p.atSchedule pending kt tl h.user.1
  · have facts := p.scan.parkFacts (by
      intro v eq
      obtain rfl := Option.some.inj eq
      exact (p.scan.blockedFacts p.blocked).2.1)
    exact firstCandidate facts p.atSchedule pending kt tl h.user.1
  · have facts := scan.parkFacts (fun _ no => nomatch no)
    refine pickTools (d := 1) facts start ?_ pending kt tl h.user.1
    rw [scanFirst.none facts.root.cur]
    refine ⟨by decide,by decide,by decide,?_,pending.ready⟩
    intro j _ hi
    obtain rfl : j = 0 := by omega
    exact skip
  exact ⟨t,a,kt,tl,pending,none,ret,facts,pick⟩

end Kernel.Proofs.Direct.ProcessSetup
