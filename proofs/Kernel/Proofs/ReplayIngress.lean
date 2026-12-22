import Kernel.Proofs.ReplaySpec
import Kernel.Proofs.RunIngress

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open RunIngress
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {b c x y : PlatformState} {k n : Nat} {o : StepObs} {t : BusCpu}

omit [Kernel.Proofs.NetworkConfig] in
theorem Service.Idle.complete_eq (a : Idle b t.external.ram (complete e b t))
    (rx : Rx) (f : Idle b t.external.ram (complete (withRx e rx) b t)) :
    complete (withRx e rx) b t = complete e b t := by
  have eq : (complete (withRx e rx) b t).1.cpu.external = (complete e b t).1.cpu.external :=
    f.ram.trans a.ram.symm
  apply Prod.ext
  · let finish := fun (m : Ram) (nic : NicState) (cursor : Nat) =>
      ({cpu := {t with external := m},nic,stepNum := b.stepNum + 1,
        tsc := tscAfter e b 1,rxCursor := cursor} : PlatformState)
    let l := complete (withRx e rx) b t
    let r := complete e b t
    change finish l.1.cpu.external l.1.nic l.1.rxCursor =
      finish r.1.cpu.external r.1.nic r.1.rxCursor
    unfold l r
    rw [eq,f.nic,a.nic,f.cursor,a.cursor]
  · let obs := fun (m : List Ena.MmioWriteEvent) (tx rx : List ByteArray) (j : List Ena.DmaWrite) =>
      ({portReads := extractNewPortReads b.cpu.traceEventsRev.length t.traceEventsRev,
        portWrites := extractNewPortWrites b.cpu.traceEventsRev.length t.traceEventsRev,
        mmioWrites := m,txFrames := tx,rxFrames := rx,deviceJournal := j,
        uartWrites := t.external.writesRev.reverse} : StepObs)
    let l := (complete (withRx e rx) b t).2
    let r := (complete e b t).2
    change obs l.mmioWrites l.txFrames l.rxFrames l.deviceJournal =
      obs r.mmioWrites r.txFrames r.rxFrames r.deviceJournal
    unfold l r
    rw [f.mmio,f.tx,f.rx,f.journal,a.mmio,a.tx,a.rx,a.journal]

omit [Kernel.Proofs.NetworkConfig] in
theorem Service.rx_step (cold : Cold w b) (ht : BusStep e b t)
    (keep : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) b.cpu.external t.external.ram) (rx : Rx) :
    Kernel.Proofs.Checked.Platform.step (withRx e rx) b = Kernel.Proofs.Checked.Platform.step e b := by
  have other : BusStep (withRx e rx) b t := ht
  have idle := cold.support keep
  rw [ht.retire,other.retire,(Service.idle (e := e) (t := t) cold idle).complete_eq rx
    (Service.idle (e := withRx e rx) (t := t) cold idle)]

def ColdRx (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k b c o => ∀ rx, Edge (withRx e rx) sig k b c o

theorem Ordinary.rx (ord : Ordinary w e sig k b c o) (edge : Edge e sig k b c o) :
    ColdRx e sig k b c o := by
  obtain ⟨_,_,_,rt,_⟩ := ord
  obtain ⟨t,ht,_,_⟩ := retired_iff.mp edge
  have eq := Option.some.inj (ht.ram.symm.trans rt.ram)
  have keep : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) (raiseSignal (sig k) b).cpu.external t.external.ram := by
    rw [eq]
    exact rt.frame.mono fun p => Workspace.device rt.pre.world (p := p)
  intro rx
  unfold Edge
  rw [Service.rx_step rt.pre.cold ht keep rx]
  exact edge

omit [Kernel.Proofs.NetworkConfig] in
theorem Span.rxPrefix (path : Span e sig (ColdRx e sig) 0 b n c) (rx : Rx) :
    ∀ k ≤ n, runWith (withRx e rx) sig b k = runWith e sig b k ∧
      CoveredPrefix (withRx e rx) sig b k := by
  have both := path.map (Q := fun k x y o => Edge e sig k x y o ∧ ColdRx e sig k x y o)
    fun _ _ _ _ edge chk => ⟨edge,chk⟩
  have every := (both.traced (b₀ := b) rfl covered_zero).2.2
  intro k hk
  induction k with
  | zero => exact ⟨rfl,covered_zero⟩
  | succ k ih =>
    obtain ⟨eq,cov⟩ := ih (by omega)
    obtain ⟨ed,alt⟩ := every k (Nat.zero_le _) hk
    have atK : traceWith (withRx e rx) sig b k = traceWith e sig b k := congrArg Prod.fst eq
    refine ⟨?_,((alt rx).actual atK cov).1⟩
    rw [runWith_succ,runWith_succ,eq]
    have hx : Kernel.Proofs.Checked.Platform.step (withRx e rx) (raiseSignal (sig k) (runWith e sig b k).1) =
        Kernel.Proofs.Checked.Platform.step e (raiseSignal (sig k) (runWith e sig b k).1) :=
      (alt rx).trans ed.symm
    generalize runWith e sig b k = r at hx ⊢
    cases r
    dsimp only at hx ⊢
    rw [hx]

end Kernel.Proofs.Direct
