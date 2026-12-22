import Kernel.Proofs.ProcessPipeCallGuardRead

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.PrepCopy
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {j k n t u : Nat} {a b c d : PlatformState} {o : StepObs} {p : Fin 16}
  {s : TraceStates} {K : Addr → Prop} {J : Addr → UInt8 → Prop} {x : View}

private def AtReturn (e : PlatformEnv) (sig : SignalSchedule) (k : Nat)
    (a : PlatformState) : Prop :=
  (a.cpu.Event_Blocked.NMI_BLOCKED = false → a.cpu.RIP = 0x2026fb) ∧
  (a.cpu.Event_Blocked.NMI_BLOCKED = true →
    ∀ y o, Edge e sig k a y o → y.cpu.RIP = 0x2026fb)

private theorem AtReturn.step (h : AtReturn e sig k a) (edge : Edge e sig k a c o)
    (chk : InsideRead w e sig k a c o) : AtReturn e sig (k+1) c := by
  rcases chk with irq | ⟨free,ne⟩
  · cases irq with
    | enter pause =>
      refine ⟨fun free => by rw [pause.trip.block.2] at free; contradiction,?_⟩
      intro _ z r next
      obtain ⟨rfl,rfl⟩ := PlatformStepResult.next.inj (pause.trip.leave.symm.trans next)
      exact pause.matchesView.pc.trans (h.1 pause.trip.block.1)
    | leave pause =>
      exact ⟨fun _ => h.2 pause.trip.block.2 _ _ edge,
        fun bad => by rw [pause.trip.restore.unblocked] at bad; contradiction⟩
  exact (ne (h.1 free)).elim

private theorem insideBefore (path : Span e sig (InsideRead w e sig) j a t c)
    (entry : traceWith e sig b j = a) (cov : CoveredPrefix e sig b j)
    (lo : j ≤ u) (hi : u ≤ t)
    (pc : (traceWith e sig b u).cpu.RIP = 0x2026fb)
    (free : (traceWith e sig b u).cpu.Event_Blocked.NMI_BLOCKED = false) :
    AtReturn e sig t c := by
  induction path with
  | zero =>
    have eq := Nat.le_antisymm hi lo
    rw [eq,entry] at pc free
    exact ⟨fun _ => pc,fun bad => by rw [free] at bad; contradiction⟩
  | @snoc k y z r pre edge chk ih =>
    rcases Nat.lt_or_eq_of_le hi with earlier | rfl
    · exact (ih (Nat.le_of_lt_succ earlier)).step edge chk
    obtain ⟨covered,atY,_⟩ := pre.traced entry cov
    obtain ⟨_,atZ,_⟩ := edge.actual atY covered
    rw [atZ] at pc free
    exact ⟨fun _ => pc,fun bad => by rw [free] at bad; contradiction⟩

theorem InsideRead.observe (avoid : ReadAvoid K p) (handler : Trap.Handler w e sig)
    (safe : Direct.HighCert.Protects w J) (ready : HighCert.Ready w e a) (seg : Trap.Segments a)
    (same : HighCert.Matches (fun _ => False) x (view a))
    (fr : Frame (Resume.StableByte w) x.ram a.cpu.external)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS)
    (entry : ConsumeEntry p n x) (path : Span e sig (InsideRead w e sig) j a t c)
    (edge : Edge e sig t c d o) (step : InsideRead w e sig t c d o)
    (atA : traceWith e sig b j = a) (cov : CoveredPrefix e sig b j) :
    ReadRows w e sig b p t c d o := by
  rcases step with irq | ⟨free,ne⟩
  · exact ReadRows.pause irq
  have plan := consumeRows (C := False) avoid handler safe atA cov ready seg same fr kc
    entry.pc entry.reg entry.len entry.pos entry.cap entry.le
  have lo : j ≤ t := path.fold (fun l _ => j ≤ l) (Nat.le_refl _)
    (fun _ _ _ _ le _ _ => by omega)
  obtain ⟨covered,atC,_⟩ := path.traced atA cov
  obtain ⟨_,atD,obs⟩ := edge.actual atC covered
  have check : ∀ l y, Span e sig (ConsumeCheck False K J w e sig b p) j a l y →
      t < l → ReadRows w e sig b p t c d o := by
    intro l y span lt
    have hit := ((span.traced atA cov).2.2 t lo lt).2
    rw [atC,atD,obs] at hit
    exact hit
  rcases plan.until (k := t+1) (by omega) with ⟨l,y,span,lb,_,post⟩ | ⟨y,span⟩
  · by_cases lt : t < l
    · exact check l y span lt
    obtain ⟨⟨rdy,_,_,_,_,_,z,out,hz,_⟩,_,atY,_⟩ := post
    have last := insideBefore (u := l) path atA cov (by omega) (by omega)
      (by rw [atY]; exact hz.pc.trans out.pc) (by rw [atY]; exact rdy.free)
    exact (ne (last.1 free)).elim
  exact check _ _ span (Nat.lt_succ_self _)

end Kernel.Proofs.Direct.SlotModel.SysTransition
