import Kernel.Proofs.RunServiceSafeAdmin
import Kernel.Proofs.RunGuardPhysicalTeardownCommand
import Kernel.Proofs.RunGuardPhysicalTeardownWedge
import Kernel.Proofs.EgressRunStartup
import Kernel.Proofs.RunServiceSpan
import Kernel.Proofs.RunServiceTargets
import Kernel.Proofs.DmaRun
import Kernel.Proofs.RunIngressCoverage

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardPhysicalTeardown
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open EgressRun RunService
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k j h r p : Nat} {o : StepObs}
  {f : ByteArray} {live : List RxCompletion}

variable {A B : Prop}

def Source (q : Addr) : Prop := DmaRun.InputByte q ∧ 0x1604000 ≤ q.toNat

omit [Kernel.Proofs.NetworkConfig] in
theorem sourceInput {n : Nat} {q : Addr} (mem : EgressRun.Input p n q) (hi : n ≤ 1514) :
    Source q := by
  refine ⟨mem.dma hi,?_⟩
  rcases mem with desc | buf
  · change (BitVec.ofNat 64 (0x1604000 + 16 * (p % 256))).toNat ≤ q.toNat ∧ _ at desc
    rw [addr_nat (by omega)] at desc
    omega
  · exact Nat.le_trans (by decide : 0x1604000 ≤ (Tx.bufferAddr 0).toNat) buf.1

omit [Kernel.Proofs.NetworkConfig] in
theorem Phase.emission {cfg : Ena.Config} {m : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {n : Nat}
    (old : Phase A s.nic p n) (i : Ena.Input)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (wire : WireAt s.ram p f) (initial : s.txFrames = []) :
    Emission n p f (serviceTx s i).txFrames.reverse := by
  rcases old with ⟨ready,rfl,_⟩ | ⟨tail,empty | ⟨single,_,_⟩⟩
  · exact ((OnTx.queued ready).transmit (s := s) i dma wire initial).2
  · rw [idle_service i tail empty,initial]
    exact fun hit => (hit rfl).elim
  · rw [(pending_service i dma tail single).1,initial]
    exact fun hit => (hit rfl).elim

omit [Kernel.Proofs.NetworkConfig] in
theorem Phase.completeEmission {a : PlatformState} {t : BusCpu} {n : Nat}
    (old : Phase A (prepared a.nic.cfg a.nic.dev t.external.ram (e.nicInput a.stepNum)).nic p n)
    (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma) (wire : WireAt t.external.ram p f)
    (targets : DmaRun.ServiceTargets a.nic.cfg a.nic.dev t.external.ram (e.nicInput a.stepNum)) :
    Emission n p f (Direct.complete e a t).2.txFrames := by
  let i := e.nicInput a.stepNum
  let stage := prepared a.nic.cfg a.nic.dev t.external.ram i
  exact old.emission (s := stage) i dma
    (wire.during stage (DmaRun.prepare_inputs dma targets.prepare).2) (prepare_frames ..)

structure Track (A : Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j p : Nat) (f : ByteArray) (k : Nat) (x : PlatformState) : Prop where
  actual : traceWith e sig b k = x
  covered : CoveredPrefix e sig b k
  reg : Registered x
  pub : Tx.publication KernelLinkMap.pinned pin w (traceWith e sig b) (obsWith e sig b) j p 0 f
  earlier : j < k
  wire : WireAt x.cpu.external p f
  posted : Tx.publishedCount (obsWith e sig b) k = p + 1
  phase : Phase A x.nic.dev p (Tx.emittedCount (obsWith e sig b) k)
  receiver : ∃ h, Active e sig b h [] k x

theorem Track.openAQ (old : Track A w e sig b j p f k x) (hb : Booted pin w e b)
    (ready : ReadyToFetch x.nic.dev p) : x.nic.dev.ctrl.wedged = false := by
  obtain ⟨_,_,run⟩ := old.receiver
  obtain ⟨_,tx,_,_,_,_,live⟩ := ready.queue
  have safe := WedgeSafe.reached hb sig k
  rw [old.actual] at safe
  exact safe.openAQ tx live run.ring.queue rfl

theorem Track.retire (old : Track A w e sig b j p f k x)
    (hb : Booted pin w e b) (edge : Edge e sig k x y o)
    (safe : Preserves e sig k x y o) (silent : Tx.txDoorbellWrites o = [])
    (source : ∃ m, retiredMemory e (raiseSignal (sig k) x) = some m ∧ Frame Source x.cpu.external m)
    (prepare : ∀ (m : Ram), retiredMemory e (raiseSignal (sig k) x) = some m →
      barEvents x.nic.cfg m = o.mmioWrites → ∀ i : Ena.Input,
      Phase B (prepared x.nic.cfg x.nic.dev m i).nic p (Tx.emittedCount (obsWith e sig b) k)) :
    Track B w e sig b j p f (k+1) y ∧ RunIngress.ServiceAt e (steppedWith e sig b k) ∧
    Emission (Tx.emittedCount (obsWith e sig b) k) p f (obsWith e sig b k).txFrames := by
  obtain ⟨cv,atY,out⟩ := edge.actual old.actual old.covered
  obtain ⟨h,active⟩ := old.receiver
  have next := (active.edge edge safe).1
  have atX := old.actual
  subst x
  obtain ⟨t,cpu,rfl,rfl⟩ := retired_iff.mp edge
  let a := steppedWith e sig b k
  have nic : a.nic = (traceWith e sig b k).nic := (raised_fields _ _).1
  have dma : a.nic.cfg.dma = c6iMetalLayout.nicDma := (DmaRun.config hb sig k).1
  obtain ⟨m,ret,fr⟩ := source
  have before := Option.some.inj (cpu.ram.symm.trans ret)
  subst m
  have wire := old.wire.frame (fr.mono fun _ hp => sourceInput hp old.wire.hi)
  have stage : Phase B (prepared a.nic.cfg a.nic.dev t.external.ram (e.nicInput a.stepNum)).nic
      p (Tx.emittedCount (obsWith e sig b) k) := by
    rw [nic]
    exact prepare _ cpu.ram ((DmaRun.events_at cpu).symm.trans (congrArg StepObs.mmioWrites out)) _
  have targets := active.stepTargets edge safe cpu
  have ordinary := safe.eventsAt edge cpu
  rw [← nic] at ordinary
  have regs : NicBar.AdminRegs a.nic.cfg t.external.ram := by
    rw [nic]
    exact NicBar.AdminRegs.keep old.reg (safe.register.cpu cpu.ram)
  refine ⟨⟨atY,cv,old.reg.edge cpu.retire safe.register,old.pub,Nat.lt_succ_of_lt old.earlier,
    ?_,?_,?_,h,next⟩,?_,?_⟩
  · rw [← atY]
    exact wire.after cpu (DmaRun.service_inputs dma targets (e.rxFrames a.stepNum)).2
  · rw [published_succ,out,silent,old.posted]
    rfl
  · rw [emitted_succ,out]
    exact stage.retire (e := e) (a := a) (t := t) dma wire targets
  · refine .of_bus cpu targets (.of_targets targets ?_ ?_ ?_) ?_
    · exact fun ev hit isRx => absurd isRx (ordinary ev hit).2
    · exact fun _ _ => RunIngress.AqLayout.capture regs (fun ev hit => (ordinary ev hit).1)
    · intro prep _
      exact stage.readsTx dma (wire.during prep (DmaRun.prepare_inputs dma targets.prepare).2)
    · intro _
      obtain ⟨_,run⟩ := active
      change DmaRun.SafeAdmin (DmaRun.captureStep a.nic.cfg a.nic.dev t.external.ram).nic
        (DmaRun.captureStep a.nic.cfg a.nic.dev t.external.ram).ram
      rw [nic]
      exact (run.capture edge cpu safe).safeAdmin
  · rw [out]
    exact stage.completeEmission (e := e) (a := a) (t := t) dma wire targets

end Kernel.Proofs.Direct.RunGuardPhysicalTeardown
