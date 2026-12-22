import Kernel.Proofs.ProcessPipeVectorSegments

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Attributed
open ProcessPipeVector (CheckAt)
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {i : Fin 16} {t ret acc : Addr} {k n j : Nat} {x y z : View} {a c d : PlatformState}

abbrev ReadEntry (w : InitialWorld) (i : Fin 16) (t : Addr) (x c d : View) : Prop :=
  Inner w i t x c d ∧ d.regs[6] = x.regs[6]

abbrev WriteEntry (w : InitialWorld) (i : Fin 16) (t : Addr) (x c d : View) : Prop :=
  Writev.WInner w i t x c d ∧ d.regs[6] = x.regs[6]

theorem callPlanS (he : EnvValid c6iMetalLayout e) (env : Env i t x) (small : x.regs[1].toNat ≤ 16)
    (ready : HighCert.Ready w e c) (seg : Trap.Segments c)
    (r : Round w i t ret x k acc (view c)) (kc : Direct.SysTransition.kernelCode c.cpu.CS)
    (chan : Direct.FsRun.SameChannels x.ram (view c).ram) :
    Resume.PlanCost e sig (CheckAt w e sig C (UserCopy.Bulk.slotStores true i) i x false j c) 5 j c
      (fun _ d => (Trail w e c d ∧ ReadEntry w i t x (view c) (view d) ∧
        Direct.FsRun.SameChannels x.ram (view d).ram) ∧ Direct.SysTransition.kernelCode d.cpu.CS) := by
  have lo := env.lo
  have hi := env.hi
  have stack : Inside Workspace t 384 :=
    ⟨by omega,by omega,fun p l u => by unfold Workspace; omega⟩
  have entry := r.entry small ⟨lo,hi⟩
  have cert := callReadK r.head stack entry (by omega) (by omega)
  refine (Attributed.stackPlanK (i := i) (x := x) (wr := false) (C := C) (j := j) he ready seg
    (UserCopy.Bulk.slotStores.protects ready.world true i) kc cert).weaken ?_
  intro _ d ⟨res,code⟩
  obtain ⟨tr,y,at₀,pcy,regs,mem⟩ := TrapResult.split res
  have keep : Direct.HighCert.Backing (view c).ram (view d).ram := tr.2.2.2.2.2.1
  have rg (j : Nat) (hj : j < 32) : (view d).regs[j] = y.regs[j] := by rw [regs]
  have b56 : (t+56).toNat = t.toNat+56 := addr_sum _ 56 (by omega)
  have st : Frame (fun p => ¬ Window (t.toNat+56) 8 p) (view c).ram y.ram := by
    rw [at₀.mem]
    have := storeFrame (view c).ram (t+56) (0x202943 : Addr) (by omega)
    rw [b56] at this
    exact this
  have far : Frame (fun p => Inputs p ∧ ¬ Window (t.toNat+56) 8 p) (view c).ram (view d).ram :=
    (st.mono fun _ hp => hp.2).trans (mem.mono fun _ hp => hp.1)
  have off (q : Addr) (hq : q.toNat < 0x1220000 ∨ 0x1240000 ≤ q.toNat) :
      ¬ Window (t.toNat+56) 8 q := fun win => by unfold Window at win; omega
  have ctx := residentMove r.ctx far (fun q hq => ⟨layoutIn hq,off q (.inl (by
      have := layoutLow hq; omega))⟩)
    (fun q hq => ⟨pagesIn hq,off q (.inr (by have := pagesHigh hq; omega))⟩) keep
  have tables := r.tables.frame (far.mono fun q hq =>
    ⟨Direct.FsRun.Records.input hq,off q (.inl (by have := recordsLow hq; omega))⟩)
  have g56 : Inside Inputs (t+56) (64/8) :=
    (stack.sub 56 8 (by decide)).mono fun _ hp => Workspace.input hp
  have fetch : memLoad (view d).ram (t+56) 64 = (0x202943 : Addr) := by
    rw [mem.load g56,at₀.mem,read_back _ _ _ (by decide) (by decide)]
  have chanD : Direct.FsRun.SameChannels x.ram (view d).ram :=
    chan.trans (Direct.FsRun.TableBytes.channels (far.mono fun q hq =>
      ⟨Direct.FsRun.Records.input (Direct.FsRun.TableBytes.records hq),
        off q (.inl (by have := recordsLow (Direct.FsRun.TableBytes.records hq); omega))⟩))
  refine ⟨⟨tr,⟨⟨⟨pcy.trans at₀.pc,(rg 4 (by decide)).trans at₀.sp,
      by simpa using stack.sub 0 64 (by decide),fetch,by decide⟩,
    (rg 7 (by decide)).trans (at₀.proc.trans (r.r15.trans env.proc)),
    (rg 3 (by decide)).trans (at₀.keep 3 (by decide) (by decide)),
    (rg 5 (by decide)).trans (at₀.keep 5 (by decide) (by decide)),
    (rg 12 (by decide)).trans (at₀.keep 12 (by decide) (by decide)),
    (rg 13 (by decide)).trans (at₀.keep 13 (by decide) (by decide)),
    (rg 14 (by decide)).trans (at₀.keep 14 (by decide) (by decide)),
    (rg 15 (by decide)).trans (at₀.keep 15 (by decide) (by decide)),
    far.mono fun q hq => ⟨stackInput (by have := hq.1.1; omega) hq.1.2,hq.2⟩,
    r.unt.trans (far.mono fun q hq => ⟨hq.1,fun win => by
      have := hq.2.1; unfold Window at win; omega⟩),
    ctx,tables,r.pool.keep keep⟩,
      (rg 6 (by decide)).trans (at₀.fd.trans r.fd)⟩,chanD⟩,code⟩

open Writev in
theorem callPlanW (he : EnvValid c6iMetalLayout e) (env : Env i t x) (small : x.regs[1].toNat ≤ 16)
    (deep : 0x1220070 ≤ t.toNat) (ready : HighCert.Ready w e c) (seg : Trap.Segments c)
    (r : WRound w i t ret x k acc (view c)) (kc : Direct.SysTransition.kernelCode c.cpu.CS) :
    Resume.PlanCost e sig (CheckAt w e sig C (HighCopy.PoolLog w) i x true j c) 5 j c
      (fun _ d => (Trail w e c d ∧ WriteEntry w i t x (view c) (view d)) ∧
        Direct.SysTransition.kernelCode d.cpu.CS) := by
  have lo := env.lo
  have hi := env.hi
  have stack : Inside Workspace t 384 :=
    ⟨by omega,by omega,fun p l u => by unfold Workspace; omega⟩
  have entry := entryW r.lt small ⟨lo,hi⟩
  have cert := callWriteK r.head stack entry (by omega) (by omega)
  refine (Attributed.stackPlanK (i := i) (x := x) (wr := true) (C := C) (j := j) he ready seg (HighCopy.PoolLog.protects ready.world) kc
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
  refine ⟨⟨tr,⟨⟨⟨⟨⟨pcy.trans at₀.pc,proc,?_,?_,?_,by decide⟩,?_,io.data,tree,io.slots i,present⟩,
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
      unfold DwordCompare.Write.DriverWindow at hq; omega))⟩),
    r.high.trans (far.mono fun q hq => ⟨stackInput (by have := hq.1; omega) hq.2,fun win => by
      have := hq.1; unfold Window at win; omega⟩),
    io,
    r.chan.trans (Direct.FsRun.TableBytes.channels (far.mono fun q hq =>
      ⟨Direct.FsRun.Records.input (Direct.FsRun.TableBytes.records hq),
        off q (.inl (by have := recordsLow (Direct.FsRun.TableBytes.records hq); omega))⟩))⟩,
    (rg 6 (by decide)).trans (at₀.fd.trans r.fd)⟩⟩,code⟩
  · rw [rg 4 (by decide),at₀.sp,e56]
  · rw [e32]
    exact ⟨by omega,by omega⟩
  · rw [e56]
    exact fetch
  · exact ⟨by omega,by omega⟩
  · exact Nat.le_trans (by omega) (Nat.le_of_eq b48.symm)

end Kernel.Proofs.Direct.SlotModel.VectorIO.Attributed
