import Kernel.Proofs.FamilyVectorIOWriteLoopPlan
import Kernel.Proofs.FamilyVectorIOWriteCopyRun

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

theorem copyPublic (hw : valid w) (h : Caller t ret x) (env : Env i t x)
    (small : x.regs[1].toNat ≤ 16) :
    ∃ n, ∀ {C : Prop} {J : Addr → UInt8 → Prop} {y : View}, AtCopy t x y →
      (C → i ≠ 0) →
      (C → ∀ k, k < (x.regs[1] <<< 4).toNat →
        ¬ Kernel.Spec.PageTable.privatePage.contains (t+64 + bump k)) →
      HighCert.ATrackTP w C SysTransition.ParkKeep (fun _ => False) J n y
        (Direct.UserCopy.Bulk.Result false i x.regs[2] (t+64) (x.regs[1] <<< 4) (t-16) 0x2029ff y) := by
  obtain ⟨n,run⟩ := StackCopy.UserCopy.Bulk.copyTameP hw x.ram false i x.regs[2] (x.regs[1] <<< 4)
  refine ⟨n,?_⟩
  intro C J y a priv pp
  have low := copyLow h env a small
  have dst : Direct.UserCopy.Bulk.user (!false) y = t+64 := by
    simp [Direct.UserCopy.Bulk.user,a.dst]
  apply dropWorkspaceP
  refine run (copyRequest h env a) ?_ ?_ priv pp SysTransition.park_kstack ?_ (copyAvoids env small)
    (fun _ _ => low.offKey hw)
  · intro _ _
    rw [dst]
    exact low.buffers (fun _ => False) false
  · intro _ _
    exact low.journal (fun e => absurd e (by decide))
  · intro p hp
    have := hp.bounds
    omega

theorem startTrack (hw : valid w) (h : Caller t ret x) (env : Env i t x)
    (small : x.regs[1].toNat ≤ 16) :
    ∃ n, 0 < n ∧ ∀ {C : Prop} {J : Addr → UInt8 → Prop}, (C → i ≠ 0) →
      HighCert.ATrackTP w C SysTransition.ParkKeep (fun _ => False) J n x (fun z => ∃ y,
        AtCopy t x y ∧
        Direct.UserCopy.Bulk.Result false i x.regs[2] (t+64) (x.regs[1] <<< 4) (t-16) 0x2029ff y z) := by
  obtain ⟨n,copy⟩ := copyPublic hw h env small
  have lo := env.lo
  have hi := env.hi
  refine ⟨17+n,by omega,fun Ci => ?_⟩
  refine HighCert.ATrackTP.bind (HighCert.ATrackTP.ofStack (toCopyK h (by omega) (by omega) small)
    SysTransition.park_kstack) fun y at₀ => ?_
  have len := shiftLen small
  have b64 : (t+64).toNat = t.toNat+64 := addr_sum _ 64 (by omega)
  refine (copy at₀ Ci fun _ k hk => notPrivate ?_).weaken fun z r => ⟨y,at₀,r⟩
  rw [show bump k = BitVec.ofNat 64 k from rfl,addr_sum _ _ (by omega),b64]
  omega

structure WCopied (w : InitialWorld) (i : Fin 16) (t ret : Addr) (x v : View) : Prop where
  pc : v.pc = 0x2029ff
  sp : v.regs[4] = t+64
  bx : v.regs[3] = x.regs[1]
  bp : v.regs[5] = t+368
  r15 : v.regs[15] = x.regs[7]
  words : UserCopy.Words (t+328) ret x v.ram
  fd : memLoad v.ram (t+320) 64 = x.regs[6]
  kept : Frame SysTransition.WriteInputs x.ram v.ram
  drv : Frame DwordCompare.Write.DriverWindow x.ram v.ram
  high : Frame (HighStack t) x.ram v.ram
  io : DwordCompare.Write.Resources v.ram
  tree : UserState.Tree v.ram i
  present : Direct.Present v.ram
  tables : Direct.FsRun.RuntimeTables w v.ram
  chan : Direct.FsRun.SameChannels x.ram v.ram

variable [Kernel.Proofs.NetworkConfig]

theorem startPlanW (he : EnvValid c6iMetalLayout e) (h : Caller t ret (view a))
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
      unfold DwordCompare.Write.DriverWindow at hq; omega))⟩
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
