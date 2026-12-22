import Kernel.Proofs.ProcessPipeVectorFileCount
import Kernel.Proofs.ProcessPipeVectorFileSites

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.File
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i : Fin 16} {t : Addr} {j n : Nat} {x : View} {a b : PlatformState} {Q : View → Prop}

abbrev Track (w : InitialWorld) :=
  HighCert.FileTrack (fun _ => True) w False SysTransition.PhysKeep NoDev (HighCopy.PoolLog w)

theorem tracked (he : EnvValid c6iMetalLayout e) (ready : HighCert.Ready w e a)
    (seg : Trap.Segments a) (kc : Direct.SysTransition.kernelCode a.cpu.CS)
    (cert : Track w n (view a) Q) :
    Resume.PlanCost e sig Prior n j a (fun _ c =>
      HighCert.TrapResult NoDev w e a Q c ∧ Direct.SysTransition.kernelCode c.cpu.CS) := by
  have plan := SysTransition.Files.followCodeUK (I := fun _ _ => True) (i := j)
    (SysTransition.Files.fileTrapCode (e := e) (sig := sig) cert)
    (Trap.handler he) ready seg (.refl _) (.refl _) (HighCopy.PoolLog.protects ready.world)
    Direct.HighCert.Policy.none trivial
    (fun p => SysTransition.TameKcS.pause p fun _ hp => SysTransition.PhysKeep.nmi hp) kc
  exact (Resume.PlanCost.map plan (Q := Prior) fun _ _ _ _ _ hit =>
    ⟨trivial,hit.1.1.1.1.priv.1,hit.2⟩).weaken fun h => ⟨h.1.2,h.2⟩

theorem stack (he : EnvValid c6iMetalLayout e) (ready : HighCert.Ready w e a)
    (seg : Trap.Segments a) (kc : Direct.SysTransition.kernelCode a.cpu.CS)
    (cert : StackCopy.Files.SCertU n (view a) Q) :
    Resume.PlanCost e sig Prior n j a (fun _ c =>
      HighCert.TrapResult NoDev w e a Q c ∧ Direct.SysTransition.kernelCode c.cpu.CS) :=
  tracked he ready seg kc (HighCert.FileTrack.ofStack cert SysTransition.phys_kstack)

theorem splitResult (r : HighCert.TrapResult NoDev w e a Q b) :
    Trail w e a b ∧ ∃ y, Q y ∧ (view b).pc = y.pc ∧ (view b).regs = y.regs ∧
      Frame Inputs y.ram (view b).ram ∧ Frame (Resume.StableByte w) y.ram b.cpu.external := by
  obtain ⟨ready,seg,k,d,ca,ba,y,q,rel,fr⟩ := r
  exact ⟨⟨ready,seg,k,d,ca,ba,y,trivial,rel,fr⟩,y,q,rel.pc,rel.regs,
    rel.mem.mono (fun _ hp => Direct.HighCert.Support.inputs _ hp),fr⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem prologue (hw : valid w) (h : Caller t 0x200cae x) (env : Env i t x)
    (small : x.regs[1].toNat ≤ 16) :
    ∃ n, Track w n x (fun z => ∃ y, AtCopy t x y ∧
      Direct.UserCopy.Bulk.Result false i x.regs[2] (t+64) (x.regs[1] <<< 4) (t-16) 0x2029ff y z) := by
  obtain ⟨n,run⟩ := StackCopy.UserCopy.Bulk.fileIn (P := fun _ => True) hw x.ram i x.regs[2]
    (x.regs[1] <<< 4)
  have lo := env.lo
  have hi := env.hi
  refine ⟨17+n,HighCert.FileTrack.bind (HighCert.FileTrack.ofStack
    (Sites.toCopyK h (by omega) (by omega) small) SysTransition.phys_kstack) ?_⟩
  intro y at₀
  have low := copyLow h env at₀ small
  have dst : Direct.UserCopy.Bulk.user (!false) y = t+64 := by
    simp [Direct.UserCopy.Bulk.user,at₀.dst]
  apply HighCert.FileTrack.journal_outside
  refine (run (copyRequest h env at₀) ?_ ?_ False.elim False.elim SysTransition.phys_kstack
    ?_ (SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.VectorIO.copyAvoids env small)
    (fun _ _ => low.offKey hw) trivial).weaken fun z r => ⟨y,at₀,r⟩
  · intro _ _
    rw [dst]
    exact low.buffers (fun _ => False) false
  · intro _ _
    exact low.journal (fun eq => absurd eq (by decide))
  · intro p hp
    have := hp.bounds
    omega

theorem start (he : EnvValid c6iMetalLayout e) (h : Caller t 0x200cae (view a))
    (env : Env i t (view a)) (small : (view a).regs[1].toNat ≤ 16)
    (ready : HighCert.Ready w e a) (seg : Trap.Segments a)
    (fs : Direct.FsRun.RuntimeTables w a.cpu.external) (io : DwordCompare.Write.Resources a.cpu.external)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS) :
    ∃ n, Resume.PlanCost e sig Prior n j a (fun _ c =>
      (Trail w e a c ∧ WCopied w i t 0x200cae (view a) (view c)) ∧
      Direct.SysTransition.kernelCode c.cpu.CS ∧
      ((view c).regs[0] = 0 → ProcessPipeVector.Copied w i t a c)) := by
  obtain ⟨n,track⟩ := prologue ready.world h env small
  have lo := env.lo
  have hi := env.hi
  have len := shiftLen small
  refine ⟨n,(tracked (sig := sig) (j := j) he ready seg kc track).weaken fun {_ c} hh => ?_⟩
  obtain ⟨res,code⟩ := hh
  obtain ⟨tr,z,⟨y,at₀,r⟩,pcz,regs,mem,stable⟩ := splitResult res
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
  refine ⟨⟨tr,⟨(pcz.trans r.pc),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩,code,?_⟩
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

  · intro ok
    refine ⟨h,env,small,?_,y,z,at₀,r,(rg 0 (by decide)).symm.trans ok,mem⟩
    exact (far.mono fun p hp => by
      have no := hp.2
      unfold StackCopy.KStack at no
      omega).trans (stable.mono fun _ hp => hp.1)

end Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.File
