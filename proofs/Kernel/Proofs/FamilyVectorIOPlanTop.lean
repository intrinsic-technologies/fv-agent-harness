import Kernel.Proofs.FamilyVectorIOPlanStart
import Kernel.Proofs.FamilyVectorIOPlanRound

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel.StackCopy (SCert)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {i : Fin 16} {t ret : Addr} {j : Nat} {x : View} {a b : PlatformState}

omit [Kernel.Proofs.NetworkConfig] in
theorem invalidK (h : Caller t ret x) (lo : 0x1220000 ≤ t.toNat) (hi : t.toNat + 384 ≤ 0x1240000)
    (bad : 17 ≤ x.regs[1].toNat) :
    SCert (10+(1+(1+9))) x (Exited t ret x einval
      (memStore (UserCopy.saved (t+328) x) (t+320) x.regs[6])) := by
  refine StackCopy.SCert.bind (enterK h lo hi) fun y e => ?_
  apply StackCopy.SCert.atPc e.pc
  refine StackCopy.SCert.issue VectorIO.ip2028df rfl trivial (fun _ => StackCopy.InStack.nil)
    (StackCopy.tame_auto VectorIO.ip2028df StackCopy.bool_true_rfl StackCopy.mxField_rfl) fun _ => ?_
  change SCert (1+9) ⟨0x2028e3,y.regs,(cmpSpec y.regs[1] 16).store y.flags,y.ram⟩ _
  refine StackCopy.Rules.jcc32 VectorIO.ip2028e3 0x20299f 0x2028e9 (by decide +kernel) rfl
    (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store,e.cnt,above16 _ bad,ite_true]
  refine StackCopy.SCert.weaken
    (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.finish h rfl e.sp ?_) ?_
  · simpa [e.mem] using h.words
  intro z out
  rw [e.r12,e.mem] at out
  exact out

omit [Kernel.Proofs.NetworkConfig] in
theorem prologueFrame (h : Caller t ret x) (hi : t.toNat + 384 ≤ 0x1240000) :
    Frame (fun p => p.toNat < t.toNat + 320 ∨ t.toNat + 376 ≤ p.toNat) x.ram
      (memStore (UserCopy.saved (t+328) x) (t+320) x.regs[6]) := by
  have b320 : (t+320).toNat = t.toNat+320 := addr_sum _ 320 (by omega)
  have b328 : (t+328).toNat = t.toNat+328 := addr_sum _ 328 (by omega)
  refine Frame.afterWrite _ _ _ ((UserCopy.saved_frame h.upper x).mono fun p hp win => ?_) ?_ ?_
  · unfold Window at win
    rw [b328] at win
    omega
  · omega
  · intro p hp l u
    omega

theorem exitFrom (env : Env i t x) {Q : View → Prop} {c g : PlatformState}
    (cp : Copied w i t ret x (view c))
    (sub : ∀ z, Q z → z.pc = 0x20299f ∧ z.regs[4] = (view c).regs[4] ∧ z.ram = (view c).ram)
    (res : HighCert.TrapResult NoDev w e c Q g) : Trail w e c g ∧ AtExit t ret x (view g) := by
  have lo := env.lo
  have hi := env.hi
  obtain ⟨tr,z,q,pcz,regs,mem⟩ := TrapResult.split res
  obtain ⟨zpc,zsp,zram⟩ := sub z q
  rw [zram] at mem
  refine ⟨tr,pcz.trans zpc,by rw [regs,zsp]; exact cp.sp,
    env.savesIn (mem.mono fun q hq => stackInput (by have := hq.1.1; omega) hq.1.2) cp.words,
    cp.unt.trans (mem.mono fun _ hp => hp.1)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem faultK {v : View} (pc : v.pc = 0x2028ff) (r : v.regs[0] ≠ 0) :
    SCert 3 v (fun z => z.pc = 0x20299f ∧ z.regs[4] = v.regs[4] ∧ z.ram = v.ram) :=
  StackCopy.SCert.weaken (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.copyCheck pc)
    fun z h => ⟨by rw [h.1,ite_eq_right r],h.2.2.1 4 (by decide) (by decide),h.2.2.2⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem emptyK {v : View} (pc : v.pc = 0x2028ff) (r : v.regs[0] = 0) (n : v.regs[3] = 0) :
    SCert (3+(2+1)) v (fun z => z.pc = 0x20299f ∧ z.regs[4] = v.regs[4] ∧ z.ram = v.ram) := by
  refine StackCopy.SCert.bind (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.copyCheck pc)
    fun y1 h1 => ?_
  have p1 : y1.pc = 0x20290f := by rw [h1.1,ite_eq_left r]
  have b3 : y1.regs[3] = 0 := by rw [h1.2.2.1 3 (by decide) (by decide),n]
  refine StackCopy.SCert.bind (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.countCheck p1)
    fun y2 h2 => ?_
  have p2 : y2.pc = 0x20299c := by rw [h2.1,ite_eq_left b3]
  refine StackCopy.SCert.weaken
    (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.noVectors p2) fun z h3 => ⟨h3.1,?_,?_⟩
  · rw [h3.2.2.1 4 (by decide) (by decide),h2.2.1,h1.2.2.1 4 (by decide) (by decide)]
  · rw [h3.2.2.2,h2.2.2,h1.2.2.2]

omit [Kernel.Proofs.NetworkConfig] in
theorem loopK {v : View} (pc : v.pc = 0x2028ff) (r : v.regs[0] = 0) (n : v.regs[3] ≠ 0)
    (bp : v.regs[5] = t+368) :
    SCert (3+(2+3)) v (fun z => z.pc = 0x202930 ∧ z.regs[14] = t+72 ∧ z.regs[13] = 0 ∧
      z.regs[12] = efault ∧ KeepsRegs [12,13,14] v.regs z.regs ∧ z.ram = v.ram) := by
  refine StackCopy.SCert.bind (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.copyCheck pc)
    fun y1 h1 => ?_
  have p1 : y1.pc = 0x20290f := by rw [h1.1,ite_eq_left r]
  have b3 : ¬ y1.regs[3] = 0 := by rw [h1.2.2.1 3 (by decide) (by decide)]; exact n
  refine StackCopy.SCert.bind (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.countCheck p1)
    fun y2 h2 => ?_
  have p2 : y2.pc = 0x202918 := by rw [h2.1,ite_eq_right b3]
  have b5 : y2.regs[5] = t+368 := by rw [h2.2.1,h1.2.2.1 5 (by decide) (by decide),bp]
  refine StackCopy.SCert.weaken
    (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.loopStart p2 b5)
    fun z h3 => ⟨h3.1,h3.2.1,h3.2.2.1,?_,?_,?_⟩
  · rw [h3.2.2.2.1 12 (by decide) (by decide),h2.2.1]
    exact h1.2.1
  · intro k hk nk
    simp at nk
    rw [h3.2.2.2.1 k hk (by simp; omega),h2.2.1,h1.2.2.1 k hk (by simp; omega)]
  · rw [h3.2.2.2.2,h2.2.2,h1.2.2.2]

end Kernel.Proofs.Direct.SlotModel.VectorIO
