import Kernel.Proofs.RunMacEarly
import Kernel.Proofs.NicExecGuard
import Kernel.Proofs.FlowCertJournal
import Kernel.Proofs.NicBarRetire
import Kernel.Proofs.NicAdminLoadGuard

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunMac

open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions MacLog

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {k : Nat} {o r : StepObs} {xs : Batch}

structure BeforeStore (e : PlatformEnv) (a : PlatformState) : Prop where
  cpu : Replays e a
  protect : Protected (storesAt e a)
  skip : Skip (storesAt e a)

omit [Kernel.Proofs.NetworkConfig] in
theorem Skip.ofWindows (safe : FlowCert.SafeLog xs) : Skip xs := by
  constructor
  · intro i v mem
    apply (safe _ _ mem).1
    change Window 0x62a9c6 6 (BitVec.ofNat 64 0x62a9c6 + BitVec.ofNat 64 i.val)
    unfold Window
    rw [← BitVec.ofNat_add,addr_nat (by omega)]
    omega
  · intro j v mem
    apply (safe _ _ mem).2
    change Window 0x62a9d8 4 (BitVec.ofNat 64 0x62a9d8 + BitVec.ofNat 64 j.val)
    unfold Window
    rw [← BitVec.ofNat_add,addr_nat (by omega)]
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem BeforeStore.high (cpu : Replays e a)
    (lo : ∀ p v, (p,v) ∈ storesAt e a → 0x62a9f0 ≤ p.toNat) :
    BeforeStore e a := by
  refine ⟨cpu,?_,Skip.ofWindows ?_⟩
  · intro i v mem
    have := lo _ _ mem
    have lim := cfg_imm i
    unfold imm inText inRO at lim
    omega
  · intro p v mem
    have := lo _ _ mem
    unfold Window
    omega

theorem BeforeStore.enter (trip : Nmi.LiveRoundTrip w e sig k a b c o r) :
    BeforeStore e (raiseSignal (sig k) a) := by
  let x := raiseSignal (sig k) a
  apply BeforeStore.high (.pushes trip.uniformEnter.1 x.cpu (Nmi.enter_bus e x))
  intro p v mem
  have h := perm_nmiFrameAddresses_subset (prof := awsInterruptProfile)
    (by decide) (by decide) trip.trip.delivery.stores p v mem
  rw [InterruptFrame.inside] at h
  omega

theorem BeforeStore.leave (trip : Nmi.LiveRoundTrip w e sig k a b c o r) :
    BeforeStore e (raiseSignal (sig (k+1)) b) := by
  apply BeforeStore.high (.unchanged trip.uniformLeave.1 rfl)
  rw [trip.trip.restore.stores]
  intro _ _ mem
  cases mem

theorem BeforeStore.ordinary (step : NicExec.Guarded w e sig k a b o) :
    BeforeStore e (raiseSignal (sig k) a) :=
  ⟨(quiet step.1).replay,(quiet step.1).protected,Skip.ofWindows step.2⟩

theorem BeforeStore.poll (h : NicAdmin.LoadCheck w e sig k a b o) :
    BeforeStore e (raiseSignal (sig k) a) := by
  apply BeforeStore.high
  · rcases h with pause | ⟨_,_,load⟩
    · exact (quiet pause.quiet).replay
    · obtain ⟨_,issue,_⟩ := load.issued
      exact .realizes issue.step issue.raw
  · intro p v mem
    have hp := (InterruptFrame.inside p).mp (NicAdmin.loadStores h p v mem)
    omega

theorem BeforeStore.bar (h : NicBar.Checked w e sig k a b o) :
    BeforeStore e (raiseSignal (sig k) a) := by
  rcases h with irq | ⟨_,off,src,ret⟩
  · cases irq with
    | enter _ trip => exact .enter trip
    | leave trip => exact .leave trip
  · obtain ⟨_,issue,_⟩ := ret.bus
    apply BeforeStore.high (.realizes issue.step issue.raw)
    rw [ret.stores]
    intro p v mem
    obtain ⟨j,hj,rfl,_⟩ := (BusMemory.entry_iff (NicBar.ptr off) p (src.value (view a)) v).mp mem
    have lo := issue.word.lo
    have hi := issue.word.hi
    change j < 4 at hj
    rw [addr_sum _ _ (by omega)]
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem BeforeStore.dma {t : BusCpu} {d : Effect} (bus : BusStep e a t)
    (raw : Realizes (input e a) t d) (allow : FlowCert.DmaWrite d.write) : BeforeStore e a := by
  apply BeforeStore.high (.realizes bus raw)
  rw [bus.stores,raw.bus,(allow.log _).1,show (input e a).external.storesRev = [] from rfl,
    List.append_nil,List.reverse_reverse]
  intro p v mem
  generalize d.write = wr at allow mem
  cases wr with
  | none => contradiction
  | @store n addr value =>
    change Inside FlowCert.Dma addr (n/8) at allow
    obtain ⟨j,hj,rfl,_⟩ := (BusMemory.entry_iff addr p value v).mp mem
    have lo := (allow.byte j hj).bounds
    omega

theorem BeforeStore.flow (step : FlowCert.Guarded w e sig k a b o) :
    BeforeStore e (raiseSignal (sig k) a) := by
  have safe := Skip.ofWindows step.2
  cases step.1.evidence with
  | enter trip => exact .enter trip
  | leave trip => exact .leave trip
  | ordinary ready back clear cert matchView =>
    have pre := ready.raise (sig k)
    have eq := view_raise (sig k) a
    cases cert with
    | @issue _ _ _ pc op which ip g _ =>
      have rip : (raiseSignal (sig k) a).cpu.RIP = pc :=
        (congrArg View.pc eq).trans (matchView.pc.trans ip)
      rcases which with site | dma
      · have guard := (site.stable matchView g).1
        obtain ⟨_,h⟩ := pre.issue clear (op := op) (rip.symm ▸ site) (eq.symm ▸ guard)
        exact ⟨(issued h).replay,(issued h).protected,safe⟩
      · have guard := (dma.stable matchView g).1
        have bk : FlowCert.DmaBacked (raiseSignal (sig k) a).cpu.external := by
          rw [(raised_fields (sig k) a).2.2.2.2.1]
          exact back
        obtain ⟨_,u,allow,raw⟩ := FlowCert.DmaSite.issue (op := op) (rip.symm ▸ dma) pre
          clear bk (eq.symm ▸ guard) (sampleAt (input e (raiseSignal (sig k) a)) op.bytes.length
            (raiseSignal (sig k) a).tsc)
        exact BeforeStore.dma u.1 raw allow

end Kernel.Proofs.Direct.RunMac
