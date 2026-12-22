import Kernel.Proofs.ChildVectorPassive
import Kernel.Proofs.ChildVectorCopy

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.Child
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ChildVector
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i : Fin 16} {t ret : Addr} {j : Nat} {x : View} {a : PlatformState}

theorem prologue (rows : Recording)
    (hw : valid w) (h : Caller t ret x) (env : Env i t x) (small : x.regs[1].toNat ≤ 16) :
    ∃ n, 0 < n ∧ HighCert.ATrackTP w (i ≠ 0) rows.region NoDev (HighCopy.PoolLog w)
      n x (fun z => ∃ y, AtCopy t x y ∧
        Direct.UserCopy.Bulk.Result false i x.regs[2] (t+64) (x.regs[1] <<< 4) (t-16) 0x2029ff y z) := by
  obtain ⟨n,run⟩ := StackCopy.UserCopy.Bulk.copyTameP hw x.ram false i x.regs[2] (x.regs[1] <<< 4)
  have lo := env.lo
  have hi := env.hi
  refine ⟨17+n,by omega,?_⟩
  refine HighCert.ATrackTP.bind (HighCert.ATrackTP.ofStack (toCopyK h (by omega) (by omega) small)
    (fun _ hp => rows.stack hp)) fun y at₀ => ?_
  have low := copyLow h env at₀ small
  have dst : Direct.UserCopy.Bulk.user (!false) y = t+64 := by
    simp [Direct.UserCopy.Bulk.user,at₀.dst]
  have away : ∀ k, k < (x.regs[1] <<< 4).toNat → ¬ rows.region (t+64 + bump k) := by
    intro k hk keep
    have len := shiftLen small
    have b64 : (t+64).toNat = t.toNat+64 := addr_sum _ 64 (by omega)
    apply rows.stack keep
    unfold StackCopy.KStack bump
    rw [addr_sum _ _ (by omega),b64]
    omega
  have clear : ∀ k, k < (x.regs[1] <<< 4).toNat →
      ¬ Kernel.Spec.PageTable.privatePage.contains (t+64 + bump k) := by
    intro k hk
    apply notPrivate
    have len := shiftLen small
    have b64 : (t+64).toNat = t.toNat+64 := addr_sum _ 64 (by omega)
    rw [show bump k = BitVec.ofNat 64 k from rfl,addr_sum _ _ (by omega),b64]
    omega
  apply dropWorkspaceP
  refine (run (C := i ≠ 0) (copyRequest h env at₀) ?_ ?_ id (fun _ => clear) (fun _ hp => rows.stack hp)
    (fun p hp => Nat.lt_trans (rows.low hp) (by decide)) away (fun _ _ => low.offKey hw)).weaken
    fun z res => ⟨y,at₀,res⟩
  · intro _ _
    rw [dst]
    exact low.buffers (fun _ => False) false
  · intro _ _
    exact low.journal (fun eq => absurd eq (by decide))

def TablesAt (i : Fin 16) (t : Addr) (a c : PlatformState) : Prop :=
  ∀ z, Original i z a → (view c).regs[0] = 0 →
    ∃ entries, ChildVector.Table z i entries ∧ Packed c.cpu.external (t+64) entries

theorem start (rows : Recording)
    (he : EnvValid c6iMetalLayout e) (h : Caller t ret (view a))
    (env : Env i t (view a)) (small : (view a).regs[1].toNat ≤ 16)
    (ready : HighCert.Ready w e a) (seg : Trap.Segments a)
    (fs : Direct.FsRun.RuntimeTables w a.cpu.external) (io : DwordCompare.Write.Resources a.cpu.external)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (rows.check w e sig i j a) n j a
      (fun _ c => (Trail w e a c ∧ WCopied w i t ret (view a) (view c)) ∧
        Direct.SysTransition.kernelCode c.cpu.CS ∧ Retained a c ∧ TablesAt i t a c) := by
  obtain ⟨n,pos,track⟩ := prologue rows ready.world h env small
  have lo := env.lo
  have hi := env.hi
  have len := shiftLen small
  refine ⟨n,pos,(ChildVector.trackPlan (i := i) (u := j) (a := a) (j := j) rows
    he ready seg kc track).weaken fun {_ c} hh => ?_⟩
  obtain ⟨res,code,kept⟩ := hh
  obtain ⟨tr,z,⟨y,at₀,r⟩,pcz,regs,mem⟩ := TrapResult.split res
  have array : TablesAt i t a c := by
    intro issue orig ok
    rw [regs] at ok
    exact retainedTable orig h env small at₀ r ok mem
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
  refine ⟨⟨tr,⟨(pcz.trans r.pc),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩,code,kept,array⟩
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

end Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.Child
