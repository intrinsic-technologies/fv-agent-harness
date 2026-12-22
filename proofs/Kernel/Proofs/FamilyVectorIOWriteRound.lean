import Kernel.Proofs.FamilyVectorIOWritePost
import Kernel.Proofs.FamilyVectorIOStrongTop
import Kernel.Proofs.NicAdminMacWriteTrap
import Kernel.Proofs.NicAdminMacWritePost
import Kernel.Proofs.SysTransitionWriteParkReturn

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

def HighStack (t q : Addr) : Prop := t.toNat + 384 ≤ q.toNat ∧ q.toNat < 0x1240000

omit [Kernel.Proofs.NetworkConfig] in
theorem driverIn {q : Addr} (hq : DwordCompare.Write.DriverWindow q) : Inputs q := by
  unfold DwordCompare.Write.DriverWindow at hq
  exact .inl (.inl ⟨by omega,by omega⟩)

structure WRound (w : InitialWorld) (i : Fin 16) (t ret : Addr) (x : View) (k : Nat) (acc : Addr)
    (c : View) : Prop where
  head : Head t (t+64 + bump (16*k)) c
  bx : c.regs[3] = x.regs[1] - bump k
  r12 : c.regs[12] = efault
  r13 : c.regs[13] = acc
  r15 : c.regs[15] = x.regs[7]
  lt : k < x.regs[1].toNat
  words : UserCopy.Words (t+328) ret x c.ram
  fd : memLoad c.ram (t+320) 64 = x.regs[6]
  kept : Frame SysTransition.WriteInputs x.ram c.ram
  drv : Frame DwordCompare.Write.DriverWindow x.ram c.ram
  high : Frame (HighStack t) x.ram c.ram
  io : DwordCompare.Write.Resources c.ram
  tree : UserState.Tree c.ram i
  present : Direct.Present c.ram
  tables : Direct.FsRun.RuntimeTables w c.ram
  chan : Direct.FsRun.SameChannels x.ram c.ram

structure WInner (w : InitialWorld) (i : Fin 16) (t : Addr) (x : View) (c d : View) : Prop where
  src : DwordCompare.Write.Source w i (t-48) 0x202a43 d
  bx : d.regs[3] = c.regs[3]
  bp : d.regs[5] = c.regs[5]
  r12 : d.regs[12] = c.regs[12]
  r13 : d.regs[13] = c.regs[13]
  r14 : d.regs[14] = c.regs[14]
  r15 : d.regs[15] = c.regs[15]
  above : Frame (Kept56 t) c.ram d.ram
  kept : Frame SysTransition.WriteInputs x.ram d.ram
  drv : Frame DwordCompare.Write.DriverWindow x.ram d.ram
  high : Frame (HighStack t) x.ram d.ram
  io : DwordCompare.Write.Resources d.ram
  chan : Direct.FsRun.SameChannels x.ram d.ram

omit [Kernel.Proofs.NetworkConfig] in
theorem entryW (lt : k < x.regs[1].toNat) (small : x.regs[1].toNat ≤ 16)
    (env : 0x1220060 ≤ t.toNat ∧ t.toNat + 384 ≤ 0x123fff8) :
    Inside Workspace (t+64 + bump (16*k)) 16 := by
  have := env.1
  have := env.2
  have b64 : (t+64).toNat = t.toNat+64 := addr_sum _ 64 (by omega)
  have bq : (t+64 + bump (16*k)).toNat = t.toNat+64+16*k := by
    rw [show bump (16*k) = BitVec.ofNat 64 (16*k) from rfl,addr_sum _ _ (by omega),b64]
  refine ⟨by omega,by omega,fun p l u => ?_⟩
  unfold Workspace
  omega

theorem callPlanW (he : EnvValid c6iMetalLayout e) (env : Env i t x) (small : x.regs[1].toNat ≤ 16)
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
      unfold DwordCompare.Write.DriverWindow at hq; omega))⟩),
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
