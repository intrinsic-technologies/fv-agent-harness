import Kernel.Proofs.ProcessFileRegularCountLanding

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.Schedule (stateWord ChangeBytes)
open ProcessOutside.ScheduleProof (Away ChoiceCutOf RejectCutsOf RestartCutOf)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

private theorem changeFields {p : Addr} (i : Fin 16) (hp : support p) : ChangeBytes i p := by
  have lo : 0x20d210 ≤ p.toNat := by
    rcases hp with (inode | ⟨t,row⟩ | ⟨t,cwd⟩) | ⟨t,state⟩
    · omega
    · unfold Window at row; omega
    · unfold Window at cwd; omega
    unfold Window at state; omega
  have hi := (inside hp).2
  refine ⟨FsRun.Records.input ⟨by omega,hi⟩,by unfold Window; omega,
    by unfold Window; omega,by unfold Window; omega,?_⟩
  unfold FxState.Save.region Window
  rw [FxState.slot_nat]
  rcases hp with (inode | ⟨t,row⟩ | ⟨t,cwd⟩) | ⟨t,state⟩
  · omega
  · unfold Window at row; omega
  · unfold Window at cwd; by_cases h : t.val < i.val <;> omega
  unfold Window at state; by_cases h : t.val < i.val <;> omega

variable [Kernel.Proofs.NetworkConfig]

private theorem earlier {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b x : PlatformState} {k l t : Nat} (lo : k < l) (hi : l < t)
    (atL : traceWith e sig b l = x)
    (head : both (traceWith e sig b k).cpu.external → both x.cpu.external)
    (next : RestartCutOf (Carries both) w e sig b l t) :
    RestartCutOf (Carries both) w e sig b k t := by
  have first : Carries both (traceWith e sig b) k l := by
    unfold Carries
    rw [atL]
    exact head
  rcases next with done | ⟨d,y,ld,dt,rest,scan,entry⟩
  · exact .inl (rulesBoth.trans (Nat.le_of_lt lo) (Nat.le_of_lt hi) first done)
  exact .inr ⟨d,y,by omega,dt,rulesBoth.trans (Nat.le_of_lt lo) (Nat.le_of_lt ld)
    first rest,scan,entry⟩

theorem choiceBoth (reject : RejectCutsOf (Carries both) UserTarget) :
    ChoiceCutOf (Carries both) UserTarget := by
  intro w e sig b u ret k x i t p run pick cov le away user
  have actual := p.actual
  rcases p.origin with ⟨allowed,kernel⟩ | ⟨rfl,allowed,ctx⟩
  · obtain ⟨owner,l,y,kl,lt,_,out⟩ := ProcessSwitch.installByUser p kernel
      (allowed.imp_right And.right) pick run le user
    obtain ⟨_,atY,_⟩ := out.landing.edges.traced (b₀ := b) rfl covered_zero
    have later : Away e sig b l t := fun r hr => away r (by omega)
    refine earlier kl lt atY ?_ ?_
    · rw [actual]
      exact stableBoth (out.frame.mono fun _ hp => changeFields owner hp)
    rcases landingBoth out.landing (Nat.le_of_lt lt) later user with done | bad
    · left
      unfold Carries
      rw [atY]
      exact done
    exact reject.ordinary out.landing bad cov (Nat.le_of_lt lt) later user
  obtain ⟨_,_,plan⟩ := (p.scan p.clearOwner).loadTrace allowed ctx pick run
  have log := plan.map (Q := ParkScanTick w e sig (some 0)) fun _ _ _ _ _ hit => .inl hit
  obtain ⟨q,z,lo,hi,_,_,pre,ctx',loc,word,active,status,_⟩ :=
    ProcessSwitch.byUser log (fun hit => hit.root.1.1.1.priv.1) actual p.covered le user
  obtain ⟨l,y,bound,lt,point⟩ := ProcessSwitch.trapInstall pre.state ctx' loc word active hi user
  have later : Away e sig b l t := fun r hr => away r (by omega)
  refine earlier (by omega : k < l) lt point.actual ?_ ?_
  · rw [actual]
    have fr := pre.frame.mono (Q := ParkOutside) fun _ hp => ParkOutside.idle hp
    apply stableBoth
    exact (fr.mono (Q := support) fun _ hp => ⟨(changeFields i hp).1,by
      have := inside hp
      unfold Window
      omega⟩).trans (point.reached.loaded.frame.mono fun _ hp => (changeFields i hp).install)
  have keep := ProcessSwitch.trapPreserved p.boot.1 point
  rcases trapLandingBoth point pre.state allowed ((keep.peer i).state.trans active)
      (status.frame (keep.peer i)) (Nat.le_of_lt lt) later user with done | bad
  · left
    unfold Carries
    rw [point.actual]
    exact done
  exact reject.fault point pre.state allowed active bad cov (Nat.le_of_lt lt) later user

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
