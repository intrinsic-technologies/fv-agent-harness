import Kernel.Proofs.FamilyVectorIOWriteParkServiceAccess
import Kernel.Proofs.FamilyVectorIOReadParkPhys

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Writev
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {i : Fin 16} {t ret acc : Addr} {k n j : Nat} {x y : View} {c d : PlatformState}

omit [Kernel.Proofs.NetworkConfig] in
theorem dwBelow {q : Addr} (hq : DwordCompare.Write.DriverWindow q) : q.toNat < 0x62a9ec := by
  unfold DwordCompare.Write.DriverWindow at hq
  omega

theorem callPlanWd (he : EnvValid c6iMetalLayout e) (env : Env i t x) (small : x.regs[1].toNat ≤ 16)
    (deep : 0x1220070 ≤ t.toNat) (ready : HighCert.Ready w e c) (seg : Trap.Segments c)
    (r : WRound w i t ret x k acc (view c)) (kc : Direct.SysTransition.kernelCode c.cpu.CS) :
    Resume.PlanCost e sig (SegCheck w e sig C (HighCopy.PoolLog w) j c) 5 j c
      (fun _ d => (Trail w e c d ∧ WInner w i t x (view c) (view d)) ∧
        Direct.SysTransition.kernelCode d.cpu.CS) := by
  have lo := env.lo
  have hi := env.hi
  have stack : Inside Workspace t 384 :=
    ⟨by omega,by omega,fun p l u => by unfold Workspace; omega⟩
  have entry := entryW r.lt small ⟨lo,hi⟩
  have cert := callWriteK r.head stack entry (by omega) (by omega)
  refine (stackPlanK (C := C) (j := j) he ready seg (HighCopy.PoolLog.protects ready.world) kc
    cert).weaken ?_
  intro _ d ⟨res,code⟩
  obtain ⟨tr,y,at₀,pcy,regs,mem⟩ := TrapResult.split res
  have keep : Direct.HighCert.Backing (view c).ram (view d).ram := tr.2.2.2.2.2.1
  have rg (j : Nat) (hj : j < 32) : (view d).regs[j] = y.regs[j] := by rw [regs]
  have b56 : (t+56).toNat = t.toNat+56 := addr_sum _ 56 (by omega)
  have st : Frame (fun p => ¬ Window (t.toNat+56) 8 p) (view c).ram y.ram := by
    rw [at₀.mem]
    have := storeFrame (view c).ram (t+56) (0x202a43 : Addr) (by omega)
    rw [b56] at this
    exact this
  have far : Frame (fun p => Inputs p ∧ ¬ Window (t.toNat+56) 8 p) (view c).ram (view d).ram :=
    (st.mono fun _ hp => hp.2).trans (mem.mono fun _ hp => hp.1)
  have off (q : Addr) (hq : q.toNat < 0x1220000 ∨ 0x1240000 ≤ q.toNat) :
      ¬ Window (t.toNat+56) 8 q := fun win => by unfold Window at win; omega
  have g56 : Inside Inputs (t+56) (64/8) :=
    (stack.sub 56 8 (by decide)).mono fun _ hp => Workspace.input hp
  have fetch : memLoad (view d).ram (t+56) 64 = (0x202a43 : Addr) := by
    rw [mem.load g56,at₀.mem,read_back _ _ _ (by decide) (by decide)]
  have e32 : t - 48 + 80 = t + 32 := by bv_omega
  have e56 : t - 48 + 80 + 24 = t + 56 := by bv_omega
  have b32 : (t+32).toNat = t.toNat+32 := addr_sum _ 32 (by omega)
  have b48 : (t - 48 : Addr).toNat = t.toNat - 48 := by
    have := t.isLt
    simp [BitVec.toNat_sub]
    omega
  have io := r.io.keep (far.mono fun q hq => ⟨by
      rcases hq with hq | hq
      · unfold Window at hq; exact .inr (.inr (.inl ⟨by omega,by omega⟩))
      · exact layoutIn hq,
    off q (.inl (by
      rcases hq with hq | hq
      · unfold Window at hq; omega
      · have := layoutLow hq; omega))⟩) fun q _ hq => keep q hq
  have tree := r.tree.frame (far.mono fun q hq => ⟨pagesIn hq,off q (.inr (by have := pagesHigh hq; omega))⟩)
  have tables := r.tables.frame (far.mono fun q hq =>
    ⟨Direct.FsRun.Records.input hq,off q (.inl (by have := recordsLow hq; omega))⟩)
  have present : Direct.Present (view d).ram := fun p hp => keep p (r.present p hp)
  have proc : (view d).regs[7] = Transport.proc KernelLinkMap.pinned i :=
    (rg 7 (by decide)).trans (at₀.proc.trans (r.r15.trans env.proc))
  refine ⟨⟨tr,⟨⟨⟨⟨pcy.trans at₀.pc,proc,?_,?_,?_,by decide⟩,?_,io.data,tree,io.slots i,present⟩,
      ?_,tables,io.layout,io.pool⟩,
    (rg 3 (by decide)).trans (at₀.keep 3 (by decide) (by decide)),
    (rg 5 (by decide)).trans (at₀.keep 5 (by decide) (by decide)),
    (rg 12 (by decide)).trans (at₀.keep 12 (by decide) (by decide)),
    (rg 13 (by decide)).trans (at₀.keep 13 (by decide) (by decide)),
    (rg 14 (by decide)).trans (at₀.keep 14 (by decide) (by decide)),
    (rg 15 (by decide)).trans (at₀.keep 15 (by decide) (by decide)),
    far.mono fun q hq => ⟨stackInput (by have := hq.1.1; omega) hq.1.2,hq.2⟩,
    r.kept.trans (far.mono fun q hq => ⟨hq.1,off q (by
      rcases hq.2 with h | h
      · exact .inl (by omega)
      · unfold BootPT.area at h; exact .inr (by omega))⟩),
    r.drv.trans (far.mono fun q hq => ⟨driverIn hq,off q (.inl (by
      have := dwBelow hq; omega))⟩),
    r.high.trans (far.mono fun q hq => ⟨stackInput (by have := hq.1; omega) hq.2,fun win => by
      have := hq.1; unfold Window at win; omega⟩),
    io,
    r.chan.trans (Direct.FsRun.TableBytes.channels (far.mono fun q hq =>
      ⟨Direct.FsRun.Records.input (Direct.FsRun.TableBytes.records hq),
        off q (.inl (by have := recordsLow (Direct.FsRun.TableBytes.records hq); omega))⟩))⟩⟩,code⟩
  · rw [rg 4 (by decide),at₀.sp,e56]
  · rw [e32]
    exact ⟨by omega,by omega⟩
  · rw [e56]
    exact fetch
  · exact ⟨by omega,by omega⟩
  · exact Nat.le_trans (by omega) (Nat.le_of_eq b48.symm)

end Kernel.Proofs.Direct.SlotModel.VectorIO.Writev

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Writev
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {i : Fin 16} {t ret : Addr} {j : Nat} {x y : View} {a : PlatformState}

omit [Kernel.Proofs.NetworkConfig] in
theorem startPlanWd [Kernel.Proofs.NetworkConfig] (he : EnvValid c6iMetalLayout e) (h : Caller t ret (view a))
    (env : Env i t (view a)) (small : (view a).regs[1].toNat ≤ 16) (Ci : C → i ≠ 0)
    (ready : HighCert.Ready w e a) (seg : Trap.Segments a)
    (fs : Direct.FsRun.RuntimeTables w a.cpu.external) (io : DwordCompare.Write.Resources a.cpu.external)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (SegCheck w e sig C (HighCopy.PoolLog w) j a) n j a
      (fun _ c => (Trail w e a c ∧ WCopied w i t ret (view a) (view c)) ∧
        Direct.SysTransition.kernelCode c.cpu.CS) := by
  obtain ⟨n,pos,track⟩ := startTrack ready.world h env small
  have lo := env.lo
  have hi := env.hi
  have len := shiftLen small
  refine ⟨n,pos,(trackPlanK (j := j) he ready seg (HighCopy.PoolLog.protects ready.world) kc
    (track (C := C) Ci)).weaken fun {_ c} hh => ?_⟩
  obtain ⟨res,code⟩ := hh
  obtain ⟨tr,z,⟨y,at₀,r⟩,pcz,regs,mem⟩ := TrapResult.split res
  have keep : Direct.HighCert.Backing (view a).ram (view c).ram := tr.2.2.2.2.2.1
  have rg (k : Nat) (hk : k < 32) : (view c).regs[k] = z.regs[k] := by rw [regs]
  have b16 : (t-16 : Addr).toNat = t.toNat - 16 := env.below16
  have bs : (t-16 : Addr) - 16 = t - 32 := by bv_omega
  have b32 : (t-32 : Addr).toNat = t.toNat - 32 := by
    rw [← bs]
    exact env.below32
  have b64 : (t+64).toNat = t.toNat+64 := addr_sum _ 64 (by omega)
  have far : Frame (fun p => p.toNat < t.toNat - 32 ∨ t.toNat + 376 ≤ p.toNat) (view a).ram z.ram := by
    refine (copyFrame h env at₀).mono (fun p hp win => ?_) |>.trans
      (r.frame.mono fun p hp => ⟨fun s => ?_,fun d => ?_⟩)
    · unfold Window at win
      omega
    · unfold Direct.UserCopy.Bulk.scratch Window at s
      rw [bs,b32] at s
      omega
    · unfold Direct.UserCopy.Bulk.dest Window at d
      simp only [Bool.false_eq_true,ite_false] at d
      rw [b64,len] at d
      omega
  have fa : Frame (fun p => Inputs p ∧ (p.toNat < t.toNat - 32 ∨ t.toNat + 376 ≤ p.toNat))
      (view a).ram (view c).ram :=
    (far.mono fun _ hp => hp.2).trans (mem.mono fun _ hp => hp.1)
  have outStack (q : Addr) (hq : q.toNat < 0x1220000 ∨ 0x1240000 ≤ q.toNat) :
      q.toNat < t.toNat - 32 ∨ t.toNat + 376 ≤ q.toNat := by omega
  have hy := at₀.mem
  have b56 : (t+56).toNat = t.toNat+56 := addr_sum _ 56 (by omega)
  have win56 : Frame (fun p => ¬ Window (t.toNat+56) 8 p)
      (memStore (UserCopy.saved (t+328) (view a)) (t+320) (view a).regs[6]) y.ram := by
    rw [hy]
    have := storeFrame (memStore (UserCopy.saved (t+328) (view a)) (t+320) (view a).regs[6]) (t+56)
      (0x2029ff : Addr) (by omega)
    rw [b56] at this
    exact this
  have copied : Frame (fun p => ¬ Window (t.toNat+56) 8 p ∧ t.toNat + 320 ≤ p.toNat ∧
      p.toNat < t.toNat + 384) (memStore (UserCopy.saved (t+328) (view a)) (t+320) (view a).regs[6])
      (view c).ram :=
    (win56.mono fun _ hp => hp.1).trans ((r.frame.mono fun p hp => ⟨fun s => by
        unfold Direct.UserCopy.Bulk.scratch Window at s
        rw [bs,b32] at s
        have := hp.2.1
        omega,fun d => by
        unfold Direct.UserCopy.Bulk.dest Window at d
        simp only [Bool.false_eq_true,ite_false] at d
        rw [b64,len] at d
        have := hp.2.1
        omega⟩).trans
      (mem.mono fun p hp => stackInput (by have := hp.2.1; omega) (by have := hp.2.2; omega)))
  have b320 : (t+320).toNat = t.toNat+320 := addr_sum _ 320 (by omega)
  have b328 : (t+328).toNat = t.toNat+328 := addr_sum _ 328 (by omega)
  refine ⟨⟨tr,⟨(pcz.trans r.pc),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩,code⟩
  · rw [rg 4 (by decide),r.sp]
    bv_omega
  · rw [rg 3 (by decide),r.bx]
    exact at₀.cnt
  · rw [rg 5 (by decide),r.bp]
    exact at₀.bp
  · rw [rg 15 (by decide),r.r15]
    exact at₀.proc
  · refine (h.words).frame ⟨by omega,by omega,fun p l u => by unfold Direct.Workspace; omega⟩
      (copied.mono fun q hq => ?_)
    unfold Window at hq
    rw [b328] at hq
    exact ⟨fun win => by unfold Window at win; omega,by omega,by omega⟩
  · have g : Inside (fun p => ¬ Window (t.toNat+56) 8 p ∧ t.toNat + 320 ≤ p.toNat ∧
        p.toNat < t.toNat + 384) (t+320) (64/8) :=
      ⟨by omega,by omega,fun p l u => ⟨fun win => by unfold Window at win; omega,by omega,by omega⟩⟩
    rw [copied.load g,read_back _ _ _ (by decide) (by decide)]
  · exact fa.mono fun q hq => ⟨hq.1,outStack q (by
      rcases hq.2 with h | h
      · exact .inl (by omega)
      · unfold BootPT.area at h; exact .inr (by omega))⟩
  · exact fa.mono fun q hq => ⟨driverIn hq,outStack q (.inl (by
      have := dwBelow hq; omega))⟩
  · exact fa.mono fun q hq => ⟨stackInput (by have := hq.1; omega) hq.2,.inr (by have := hq.1; omega)⟩
  · exact io.keep (fa.mono fun q hq => by
      rcases hq with hq | hq
      · unfold Window at hq
        exact ⟨.inr (.inr (.inl ⟨by omega,by omega⟩)),outStack q (.inl (by omega))⟩
      · exact ⟨layoutIn hq,outStack q (.inl (by have := layoutLow hq; omega))⟩) fun q _ hq => keep q hq
  · exact env.ctx.tree.frame (fa.mono fun q hq => ⟨pagesIn hq,outStack q (.inr (by
      have := pagesHigh hq; omega))⟩)
  · exact fun p hp => keep p (env.ctx.present p hp)
  · exact fs.frame (fa.mono fun q hq => ⟨Direct.FsRun.Records.input hq,outStack q (.inl (by
      have := recordsLow hq; omega))⟩)
  · exact Direct.FsRun.TableBytes.channels (fa.mono fun q hq =>
      ⟨Direct.FsRun.Records.input (Direct.FsRun.TableBytes.records hq),outStack q (.inl (by
        have := recordsLow (Direct.FsRun.TableBytes.records hq); omega))⟩)

end Kernel.Proofs.Direct.SlotModel.VectorIO.Writev

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Writev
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

theorem invalidPlanWd (he : EnvValid c6iMetalLayout e) (h : Caller t ret (view a))
    (env : Env i t (view a)) (bad : 17 ≤ (view a).regs[1].toNat)
    (ready : HighCert.Ready w e a) (seg : Trap.Segments a)
    (fs : Direct.FsRun.RuntimeTables w a.cpu.external) (kc : Direct.SysTransition.kernelCode a.cpu.CS) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (SegCheck w e sig C (HighCopy.PoolLog w) j a) n j a
      (fun _ c => HighCert.TrapResult NoDev w e a (WritevDone w t ret (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) := by
  have lo := env.lo
  have hi := env.hi
  refine ⟨_,by decide,(stackPlanK (C := C) (j := j) he ready seg
    (HighCopy.PoolLog.protects ready.world) kc
    (invalidK h (by omega) (by omega) bad)).weaken fun {_ c} hh => ?_⟩
  obtain ⟨res,code⟩ := hh
  obtain ⟨tr,z,ex,pcz,regs,mem⟩ := TrapResult.split res
  have rg (k : Nat) (hk : k < 32) : (view c).regs[k] = z.regs[k] := by rw [regs]
  rw [ex.mem] at mem
  have fr : Frame (fun q => Inputs q ∧ (q.toNat < t.toNat + 320 ∨ t.toNat + 376 ≤ q.toNat))
      (view a).ram (view c).ram :=
    ((prologueFrame h (by omega)).mono fun _ hq => hq.2).trans (mem.mono fun _ hp => hp.1)
  refine ⟨Trail.close tr ⟨pcz.trans ex.pc,(rg 4 (by decide)).trans ex.sp,
    (rg 3 (by decide)).trans ex.bx,(rg 5 (by decide)).trans ex.bp,(rg 12 (by decide)).trans ex.r12,
    (rg 13 (by decide)).trans ex.r13,(rg 14 (by decide)).trans ex.r14,(rg 15 (by decide)).trans ex.r15,
    fr.mono fun q hq => ⟨hq.1,by
      rcases hq.2 with h | h
      · exact .inl (by omega)
      · unfold BootPT.area at h; exact .inr (by omega)⟩,
    fr.mono fun q hq => ⟨driverIn hq,.inl (by have := dwBelow hq; omega)⟩,
    fr.mono fun q hq => ⟨stackInput (by have := hq.1; omega) hq.2,.inr (by have := hq.1; omega)⟩,
    fs.frame (fr.mono fun q hq => ⟨Direct.FsRun.Records.input hq,.inl (by
      have := recordsLow hq; omega)⟩),
    Direct.FsRun.TableBytes.channels (fr.mono fun q hq =>
      ⟨Direct.FsRun.Records.input (Direct.FsRun.TableBytes.records hq),.inl (by
        have := recordsLow (Direct.FsRun.TableBytes.records hq); omega)⟩)⟩,code⟩

end Kernel.Proofs.Direct.SlotModel.VectorIO.Writev

keep_read SlotModel.VectorIO.Writev.callPlanWd

keep_read SlotModel.VectorIO.Writev.startPlanWd

keep_read SlotModel.VectorIO.Writev.invalidPlanWd

vecx0_read Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.callPlanWd

vecx0_read Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.startPlanWd

vecx0_read Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.invalidPlanWd

vecxs0_read Kernel.Proofs.Direct.SlotModel.VectorIO.RxLocal0.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.callPlanWd

vecxs0_read Kernel.Proofs.Direct.SlotModel.VectorIO.RxLocal0.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.startPlanWd

vecxs0_read Kernel.Proofs.Direct.SlotModel.VectorIO.RxLocal0.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.invalidPlanWd
