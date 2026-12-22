import Kernel.Proofs.QueueBootAdminPagesPrepare

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Submit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Registry FlowCert EgressRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d x y model : PlatformState} {s a ret : Addr} {i j k l h : Nat}
  {o : StepObs} {cmd : ByteArray}

namespace AdminPages

omit [Kernel.Proofs.NetworkConfig] in
theorem spanLe {K : Check} (path : Span e sig K i b j y) : i ≤ j :=
  path.fold (fun t _ => i ≤ t) (Nat.le_refl _) fun _ _ _ _ lo _ _ => Nat.le.step lo

theorem preIdle (path : Span e sig (PC.protect (PreAq w e sig)) i b j y)
    (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma) (idle : Unposted b.nic.dev) :
    Unposted y.nic.dev := by
  refine (path.fold (fun _ a => a.nic.cfg.dma = c6iMetalLayout.nicDma ∧ Unposted a.nic.dev)
    ⟨dma,idle⟩ ?_).2
  rintro t a c r ⟨cfg,pre⟩ edge chk
  have quiet := chk.1.live.quiet.2.2
  have same := (raised_fields (sig t) a).1
  have next := edge.timing.2.2.1
  refine ⟨by rw [next,cfg],?_⟩
  obtain ⟨u,_,rfl,rfl⟩ := retired_iff.mp edge
  have up : Unposted (raiseSignal (sig t) a).nic.dev := by rw [same]; exact pre
  refine (up.retire e u (by rw [same,cfg]) ?_).1
  unfold Tx.txDoorbellWrites
  rw [quiet]
  rfl

theorem barCpu (chk : NicBar.Checked w e sig i b c o)
    (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma) : CqCpu e sig i b := by
  rcases chk with irq | ⟨_,off,_,write⟩
  · exact .quiet irq.quiet dma
  obtain ⟨_,issue,_⟩ := write.bus
  have lo := issue.word.lo
  have hi := issue.word.hi
  unfold NicBar.ptr at lo hi
  refine ⟨_,write.ram,?_⟩
  unfold NicBar.store
  refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
  intro p hp _ _
  unfold CqBytes Window at hp
  omega

theorem barFrame (path : Span e sig (PC.protect (NicBar.Checked w e sig)) i b j y)
    (state : traceWith e sig model i = b) (cov : CoveredPrefix e sig model i)
    (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma) (idle : Unposted b.nic.dev)
    (inputs : ∀ t, i ≤ t → t < j → RunIngress.BootInputsAt e (steppedWith e sig model t))
    (silent : ∀ t, i ≤ t → t < j → (obsWith e sig model t).mmioWrites = []) :
    Frame CqBytes b.cpu.external y.cpu.external := by
  have result := path.fold (fun n a =>
      i ≤ n ∧ CoveredPrefix e sig model n ∧ traceWith e sig model n = a ∧
      a.nic.cfg.dma = c6iMetalLayout.nicDma ∧
      (n ≤ j → Unposted a.nic.dev ∧ Frame CqBytes b.cpu.external a.cpu.external))
    ⟨Nat.le_refl _,cov,state,dma,fun _ => ⟨idle,.refl _⟩⟩ (by
      rintro t u v r ⟨lo,cover,eq,cfg,prev⟩ edge chk
      obtain ⟨next,after,seen⟩ := edge.actual eq cover
      refine ⟨Nat.le.step lo,next,after,by rw [edge.timing.2.2.1,cfg],?_⟩
      intro hi
      obtain ⟨pre,mem⟩ := prev (Nat.le_of_succ_le hi)
      have quiet : r.mmioWrites = [] := by rw [← seen]; exact silent t lo hi
      have covered := inputs t lo hi
      change RunIngress.BootInputsAt e (raiseSignal (sig t) (traceWith e sig model t)) at covered
      rw [eq] at covered
      obtain ⟨post,fr⟩ := step edge cfg pre quiet (barCpu chk.1 cfg) covered
      exact ⟨post,mem.trans fr⟩)
  exact (result.2.2.2.2 (Nat.le_refl _)).2

theorem beforeIssue (q : Call w e s a ret h cmd b) (he : EnvValid c6iMetalLayout e)
    (ready : ReadyToSubmit h b) (tx : BeforeTx e sig model i b)
    (lo : i ≤ k) (state : traceWith e sig model k = x)
    (inputs : ∀ t, i ≤ t → t < k → RunIngress.BootInputsAt e (steppedWith e sig model t))
    (silent : ∀ t, i ≤ t → t < k → (obsWith e sig model t).mmioWrites = [])
    (hit : (obsWith e sig model k).mmioWrites ≠ []) :
    Frame CqBytes b.cpu.external x.cpu.external := by
  have plan := q.prepareKeptCq he ready tx
  rcases plan.until (Nat.le.step lo) with ⟨l,d,path,bound,_,⟨c,bell⟩,kept,fr⟩ | ⟨d,path⟩
  · obtain ⟨cover,atL,checks⟩ := path.traced tx.state tx.cover
    have le : l ≤ k := by
      exact Nat.le_of_not_lt fun late => hit (checks k lo late).1.live.quiet.2.2
    have ring := bell.ring (sig := sig) (i := l) he q.bound kept.ready.quiet kept.ready.empty
    rcases ring.until le with ⟨m,z,_,_,endLe,sent⟩ | ⟨u,tail⟩
    · obtain ⟨n,v,r,rfl,f⟩ := sent.last
      obtain ⟨cv,atN,_⟩ := f.pauses.traced atL cover
      have event := (f.issued.edge.actual atN cv).2.2
      have ln := spanLe f.pauses
      have no := silent n (by omega) endLe
      rw [event,f.event] at no
      contradiction
    · have eq := (tail.traced atL cover).2.1.symm.trans state
      subst u
      exact fr.trans (barFrame tail atL cover kept.ready.dma (preIdle path ready.dma tx.idle)
        (fun t lt ht => inputs t (by omega) ht) fun t lt ht => silent t (by omega) ht)
  · exact (hit ((path.traced tx.state tx.cover).2.2 k lo (Nat.lt_succ_self _)).1.live.quiet.2.2).elim

end AdminPages

theorem Signalled.atBellCq (out : Signalled w e sig s a ret h cmd i b j y)
    (q : Call w e s a ret h cmd b) (he : EnvValid c6iMetalLayout e)
    (ready : ReadyToSubmit h b) (tx : BeforeTx e sig model i b) :
    ∃ l c d, Span e sig (PC.protect (PreAq w e sig)) i b l d ∧
      AtBell w e s a ret h cmd b c d ∧ Preserved h b d ∧
      Frame CqBytes b.cpu.external d.cpu.external ∧
      Span e sig (PC.protect (NicBar.Checked w e sig)) l d j y ∧ Sent w e sig h cmd l d j y := by
  obtain ⟨l,c,d,path,bell,kept,finish,sent⟩ := out.atBell
  refine ⟨l,c,d,path,bell,kept,?_,finish,sent⟩
  obtain ⟨k,x,o,_,f⟩ := sent.last
  obtain ⟨cv,atL,pre⟩ := path.traced tx.state tx.cover
  obtain ⟨cover,atK,pauses⟩ := f.pauses.traced atL cv
  have event := (f.issued.edge.actual atK cover).2.2
  have silent (t : Nat) (lo : i ≤ t) (hi : t < k) :
      (obsWith e sig model t).mmioWrites = [] := by
    rcases Nat.lt_or_ge t l with lt | ge
    · exact (pre t lo lt).1.live.quiet.2.2
    · exact (pauses t ge hi).1.tracked.quiet.2.2
  have le := Nat.le_trans (AdminPages.spanLe path) (AdminPages.spanLe f.pauses)
  have prep := ready.quiet.cover path (fun u => u.1.live.quiet.2.2) (fun u => u.1.retiredBar)
  have pause := prep.1.cover f.pauses (fun u => u.1.tracked.quiet.2.2)
    (fun u => FlowCert.PreAq.retiredBar (w := w) (.inl u))
  have checked := ((prep.2.trans pause.2).traced tx.state tx.cover).2.2
  have fr := AdminPages.beforeIssue q he ready tx le atK checked silent (by rw [event,f.event]; simp)
  have idle := AdminPages.preIdle path ready.dma tx.idle
  have last := (AdminPages.quietSpan (w := w) (f.pauses.map fun _ _ _ _ _ u => u.1)
    kept.ready.quiet idle).2
  exact fun p hp => (last p hp).symm.trans (fr p hp)

end Kernel.Proofs.Direct.NicAdmin.Submit
