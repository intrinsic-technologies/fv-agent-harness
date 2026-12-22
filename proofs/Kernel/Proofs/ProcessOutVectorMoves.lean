import Kernel.Proofs.ProcessOutVectorLoop
import Kernel.Proofs.ProcessOutVectorRecords

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.Outside
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessOutside
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {pol : VectorPolicy} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {i : Fin 16} {t ret : Addr} {j : Nat} {x : View}

theorem firstRound (env : Env i t x)
    {c d : PlatformState} (cp : WCopied w i t ret x (view c))
    (n : (view c).regs[3] ≠ 0)
    (res : HighCert.TrapResult NoDev w e c (fun z => z.pc = 0x202a30 ∧ z.regs[14] = t+72 ∧
      z.regs[13] = 0 ∧ z.regs[12] = efault ∧ KeepsRegs [12,13,14] (view c).regs z.regs ∧
      z.ram = (view c).ram) d) :
    Trail w e c d ∧ WRound w i t ret x 0 0 (view d) := by
  have lo := env.lo
  have hi := env.hi
  obtain ⟨tr,z,⟨zpc,z14,z13,z12,zkeep,zram⟩,pcz,regs,mem⟩ := TrapResult.split res
  rw [zram] at mem
  have keep : Direct.HighCert.Backing (view c).ram (view d).ram := tr.2.2.2.2.2.1
  have rg (k : Nat) (hk : k < 32) : (view d).regs[k] = z.regs[k] := by rw [regs]
  have fr : Frame (Kept56 t) (view c).ram (view d).ram :=
    mem.mono fun q hq => stackInput (by have := hq.1.1; omega) hq.1.2
  have b320 : (t+320).toNat = t.toNat+320 := addr_sum _ 320 (by omega)
  have fdin : Inside (Kept56 t) (t+320) (64/8) :=
    ⟨by omega,by omega,fun p l u => env.kept56 (by omega) (by omega)⟩
  have pos : 0 < x.regs[1].toNat := by
    rw [← cp.bx]
    rcases Nat.eq_zero_or_pos (view c).regs[3].toNat with h0 | h0
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) n
    · exact h0
  have r0 : WRound w i t ret x 0 0 (view d) := by
    refine ⟨⟨pcz.trans zpc,?_,?_,?_⟩,?_,(rg 12 (by decide)).trans z12,
      (rg 13 (by decide)).trans z13,?_,pos,env.savesIn fr cp.words,
      by rw [fr.load fdin]; exact cp.fd,cp.kept.trans (mem.mono fun _ hp => hp.1),
      cp.drv.trans (mem.mono fun _ hp => driverIn hp),
      cp.high.trans (mem.mono fun _ hp => stackInput (by have := hp.1; omega) hp.2),
      cp.io.keep (mem.mono fun q hq => by
        rcases hq with hq | hq
        · unfold Window at hq; exact .inr (.inr (.inl ⟨by omega,by omega⟩))
        · exact layoutIn hq) fun q _ hq => keep q hq,
      cp.tree.frame (mem.mono fun _ => pagesIn),fun p hp => keep p (cp.present p hp),
      cp.tables.frame (mem.mono fun _ hp => Direct.FsRun.Records.input hp),
      cp.chan.trans (Direct.FsRun.TableBytes.channels (mem.mono fun _ hp =>
        Direct.FsRun.Records.input (Direct.FsRun.TableBytes.records hp)))⟩
    · rw [rg 4 (by decide),zkeep 4 (by decide) (by decide)]
      exact cp.sp
    · rw [rg 5 (by decide),zkeep 5 (by decide) (by decide)]
      exact cp.bp
    · rw [rg 14 (by decide),z14,show bump (16*0) = 0 from rfl]
      bv_omega
    · rw [rg 3 (by decide),zkeep 3 (by decide) (by decide),cp.bx,show bump 0 = 0 from rfl]
      simp
    · rw [rg 15 (by decide),zkeep 15 (by decide) (by decide)]
      exact cp.r15
  exact ⟨tr,r0⟩

theorem afterCopy (he : EnvValid c6iMetalLayout e) (env : Env i t x) (small : x.regs[1].toNat ≤ 16)
    (deep : 0x1220070 ≤ t.toNat) (Ci : C → i ≠ 0) (calls : pol.Scalar)
    (targets : pol.eligible x.ram i x.regs[6])
    {c : PlatformState} (ready : HighCert.Ready w e c) (seg : Trap.Segments c)
    (cp : WCopied w i t ret x (view c)) (kc : Direct.SysTransition.kernelCode c.cpu.CS) :
    ∃ n, 0 < n ∧ pol.Plan w e sig C n j c
      (fun _ g => (Trail w e c g ∧ WAtExit w t ret x (view g)) ∧
        Direct.SysTransition.kernelCode g.cpu.CS) := by
  have safe := VectorFrame.noStores.protects ready.world
  by_cases r : (view c).regs[0] = 0
  rotate_left
  · exact ⟨_,by decide,(VectorFrame.kept pol ready.world (VectorFrame.VectorIO.stackPlanK
      (C := C) (j := j) he ready seg safe kc (faultK cp.pc r))).weaken
      fun hh => ⟨exitFromW env cp (fun _ q => q) hh.1,hh.2⟩⟩
  by_cases n : (view c).regs[3] = 0
  · exact ⟨_,by decide,(VectorFrame.kept pol ready.world (VectorFrame.VectorIO.stackPlanK
      (C := C) (j := j) he ready seg safe kc (emptyK cp.pc r n))).weaken
      fun hh => ⟨exitFromW env cp (fun _ q => q) hh.1,hh.2⟩⟩
  obtain ⟨m,plan⟩ := VectorPolicy.Plan.bindVariable
    (S := fun _ g => (Trail w e c g ∧ WAtExit w t ret x (view g)) ∧
      Direct.SysTransition.kernelCode g.cpu.CS)
    (VectorFrame.kept pol ready.world (VectorFrame.VectorIO.stackPlanK
      (C := C) (sig := sig) (j := j) he ready seg safe kc (loopK cp.pc r n cp.bp)))
    fun {j' d} hh => by
      obtain ⟨res,code⟩ := hh
      obtain ⟨tr,r0⟩ := firstRound env cp n res
      obtain ⟨n',_,p'⟩ := loopPlan (C := C) (sig := sig)
        he env small deep Ci calls targets _ 0 0 d j' rfl
        tr.1 tr.2.1 r0 code
      refine ⟨n',p'.weaken fun h' => ?_⟩
      exact ⟨⟨TrapResult.then tr h'.1.1,h'.1.2⟩,h'.2⟩
  exact ⟨_+m,by omega,plan⟩

theorem replay (calls : pol.Scalar) : pol.Vector := by
  intro w e sig a i t ret j C he h env deep Ci targets ready seg fs io kc
  by_cases small : (view a).regs[1].toNat ≤ 16
  rotate_left
  · obtain ⟨n,pos,path⟩ := VectorFrame.VectorIO.Writev.invalidPlanW
      (C := C) (sig := sig) (j := j) he h env (by omega) ready seg fs kc
    exact ⟨n,pos,VectorFrame.kept pol ready.world path⟩
  obtain ⟨n,pos,p⟩ := VectorFrame.VectorIO.Writev.startPlanW
    (C := C) (sig := sig) (j := j) he h env small Ci ready seg fs io kc
  obtain ⟨m,plan⟩ := VectorPolicy.Plan.bindVariable
    (S := fun _ c => HighCert.TrapResult NoDev w e a (WritevDone w t ret (view a)) c ∧
      Direct.SysTransition.kernelCode c.cpu.CS) (VectorFrame.kept pol ready.world p)
    fun {j' c} hc => by
      obtain ⟨⟨tr,cp⟩,kc'⟩ := hc
      obtain ⟨n1,_,p1⟩ := afterCopy (C := C) (sig := sig) (j := j') he env small deep Ci calls targets
        tr.1 tr.2.1 cp kc'
      obtain ⟨m1,p2⟩ := VectorPolicy.Plan.bindVariable
        (S := fun _ c => HighCert.TrapResult NoDev w e a (WritevDone w t ret (view a)) c ∧
          Direct.SysTransition.kernelCode c.cpu.CS) p1
        fun {j'' g} hg => by
          obtain ⟨⟨tr2,ex⟩,kg⟩ := hg
          exact ⟨9,VectorFrame.kept pol ready.world (VectorFrame.VectorIO.Writev.exitPlanW
            (C := C) (sig := sig) (j := j'') he env (TrapResult.then tr tr2) kg h ex)⟩
      exact ⟨n1+m1,p2⟩
  exact ⟨n+m,by omega,plan⟩

end Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.Outside

namespace Kernel.Proofs.Direct.ProcessOutside
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem liftRecords {P : Ram → Prop} : LiftRecords P := by
  intro moves frame
  let pol : VectorPolicy := {
    eligible := fun _ _ _ => True
    channels := fun _ _ => trivial
    check := fun w e sig C => OutSeg w e sig C (SlotModel.HighCopy.PoolLog w)
    step := fun hit _ _ => hit
    keep := P
    frame := frame }
  have scalar : pol.Scalar := by
    intro w e sig a i s ret k C he hw Ci src _ ready seg kc
    obtain ⟨n,pos,path⟩ := moves (C := C) (sig := sig) (k := k) he hw Ci src ready seg kc
    exact ⟨n,pos,⟨path⟩⟩
  have go : pol.Vector := SlotModel.VectorIO.Writev.Outside.replay scalar
  intro w e sig a i t ret j C he h env deep Ci ready seg fs io kc
  obtain ⟨n,pos,p⟩ := go (C := C) (sig := sig) (j := j) he h env deep Ci trivial ready seg fs io kc
  exact ⟨n,pos,p.path⟩

theorem liftMoves {M : Ram → Ram → Prop} {P : Ram → Prop} : LiftMoves M P := by
  intro moves frame after
  refine liftRecords (P := P) ?_ ?_
  · intro w e sig a i s ret k C he hw Ci src ready seg kc
    obtain ⟨n,pos,path⟩ := moves (C := C) (sig := sig) (k := k) he hw Ci src ready seg kc
    exact ⟨n,pos,path.weaken fun h => ⟨h.1,fun p => after p src.tables.boot.fs h.2⟩⟩
  intro m n fr
  exact frame (fr.mono fun _ hp => FsRun.TableBytes.records (.inl hp))

end Kernel.Proofs.Direct.ProcessOutside
