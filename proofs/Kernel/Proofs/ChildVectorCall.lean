import Kernel.Proofs.ChildVectorEdge
import Kernel.Proofs.ChildVectorPassive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.Child
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ChildVector
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def AtHead (i : Fin 16) (a : PlatformState) (t : Addr) (k : Nat) (acc : Addr)
    (c : PlatformState) : Prop :=
  ∀ z, Original i z a → ∀ p, selected16 a.cpu.external i (view a).regs[6] p true →
    ∃ pre rest, ChildVector.Cursor i p z a t k acc c.cpu.external pre rest

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i : Fin 16} {t ret acc : Addr} {u j k : Nat} {a c : PlatformState}

theorem callPlan (rows : Recording)
    (he : EnvValid c6iMetalLayout e) (env : Env i t (view a)) (small : (view a).regs[1].toNat ≤ 16)
    (deep : 0x1220070 ≤ t.toNat) (ready : HighCert.Ready w e c) (seg : Trap.Segments c)
    (r : WRound w i t ret (view a) k acc (view c)) (pos : AtHead i a t k acc c)
    (kc : Direct.SysTransition.kernelCode c.cpu.CS) :
    Resume.PlanCost e sig (rows.check w e sig i u a) 5 j c
      (fun _ d => (Trail w e c d ∧ WInner w i t (view a) (view c) (view d)) ∧
        Direct.SysTransition.kernelCode d.cpu.CS ∧
        (view d).regs[6] = (view a).regs[6] ∧ AtScalar i a t k acc (view d) ∧
        (view d).regs[1] = memLoad (view c).ram (t+64 + bump (16*k) + 8) 64) := by
  have lo := env.lo
  have hi := env.hi
  have stack : Inside Workspace t 384 :=
    ⟨by omega,by omega,fun p l u => by unfold Workspace; omega⟩
  have entry := entryW r.lt small ⟨lo,hi⟩
  have cert := callWriteK r.head stack entry (by omega) (by omega)
  refine (ChildVector.stackPlan (i := i) (u := u) (a := a) (j := j) rows he ready seg kc cert).weaken ?_
  intro _ d ⟨res,code,stable⟩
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
  have fd := (rg 6 (by decide)).trans (at₀.fd.trans r.fd)
  have cur : AtScalar i a t k acc (view d) := by
    intro z orig p selected
    obtain ⟨pre,rest,head⟩ := pos z orig p selected
    have lt : k < z.cpu.GPR[2].toNat := by rw [← orig.len]; exact r.lt
    obtain ⟨post,hit⟩ := head.focus lt
    have atPair : rest = ((view d).regs[2],(view d).regs[1]) :: post := by
      rw [rg 2 (by decide),rg 1 (by decide),at₀.base,at₀.len]
      exact hit
    rw [atPair] at head
    have pages : Frame BootPT.area c.cpu.external d.cpu.external :=
      far.mono fun p hp => ⟨Inputs.tables hp,off p (.inr (by unfold BootPT.area at hp; omega))⟩
    refine ⟨pre,post,head.transport env (far.mono ?_) (stable.count p) (stable.reads pages i)⟩
    exact fun _ hp => ⟨stackInput (by have := hp.1.1; omega) hp.1.2,hp.2⟩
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
        off q (.inl (by have := recordsLow (Direct.FsRun.TableBytes.records hq); omega))⟩))⟩⟩,code,fd,cur,(rg 1 (by decide)).trans at₀.len⟩
  · rw [rg 4 (by decide),at₀.sp,e56]
  · rw [e32]
    exact ⟨by omega,by omega⟩
  · rw [e56]
    exact fetch
  · exact ⟨by omega,by omega⟩
  · exact Nat.le_trans (by omega) (Nat.le_of_eq b48.symm)

end Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.Child
