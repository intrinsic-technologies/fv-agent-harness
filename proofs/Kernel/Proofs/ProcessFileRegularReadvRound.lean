import Kernel.Proofs.ProcessFileRegularReadv

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.RegularRead
open Direct.ProcessFiles.Regular (ReadMotion readMotion)
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {i : Fin 16} {t ret acc : Addr} {k n j : Nat} {x y z : View} {a c d : PlatformState}

structure Progress (m n : Ram) : Prop where
  channels : Direct.FsRun.SameChannels m n
  motion : ReadMotion m n

omit [Kernel.Proofs.NetworkConfig] in
theorem Progress.trans {m n r : Ram} (a : Progress m n) (b : Progress n r) : Progress m r :=
  ⟨a.channels.trans b.channels,a.motion.trans b.motion⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Progress.records {m n : Ram} (fr : Frame Direct.FsRun.Records m n) : Progress m n := by
  refine ⟨Direct.FsRun.TableBytes.channels (fr.mono fun _ hp => hp.records),ReadMotion.ofFrame ?_⟩
  apply fr.mono
  rintro p (hp | hp)
  · exact hp.records
  exact ⟨by omega,by omega⟩

theorem callPlanMotion (he : EnvValid c6iMetalLayout e) (env : Env i t x) (small : x.regs[1].toNat ≤ 16)
    (ready : HighCert.Ready w e c) (seg : Trap.Segments c)
    (r : Round w i t ret x k acc (view c)) (kc : Direct.SysTransition.kernelCode c.cpu.CS)
    (chan : Progress x.ram (view c).ram) :
    Resume.PlanCost e sig (SegCheck w e sig C (UserCopy.Bulk.slotStores true i) j c) 5 j c
      (fun _ d => (Trail w e c d ∧ Inner w i t x (view c) (view d) ∧
        Progress x.ram (view d).ram) ∧ Direct.SysTransition.kernelCode d.cpu.CS) := by
  have lo := env.lo
  have hi := env.hi
  have stack : Inside Workspace t 384 :=
    ⟨by omega,by omega,fun p l u => by unfold Workspace; omega⟩
  have entry := r.entry small ⟨lo,hi⟩
  have cert := callReadK r.head stack entry (by omega) (by omega)
  refine (stackPlanK (C := C) (j := j) he ready seg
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
  have chanD : Progress x.ram (view d).ram :=
    chan.trans (Progress.records (far.mono fun q hq =>
      ⟨Direct.FsRun.Records.input hq,
        off q (.inl (by have := recordsLow hq; omega))⟩))
  refine ⟨⟨tr,⟨⟨pcy.trans at₀.pc,(rg 4 (by decide)).trans at₀.sp,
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
    ctx,tables,r.pool.keep keep⟩,chanD⟩,code⟩

theorem innerPlanMotion (he : EnvValid c6iMetalLayout e) (env : Env i t x) (Ci : C → i ≠ 0)
    (ready : HighCert.Ready w e d) (seg : Trap.Segments d)
    (inn : Inner w i t x y (view d)) (kc : Direct.SysTransition.kernelCode d.cpu.CS)
    (chan : Progress x.ram (view d).ram) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (SegCheck w e sig C (UserCopy.Bulk.slotStores true i) j d) n j d
      (fun _ f => (Trail w e d f ∧ Back w i t x y (view f) ∧
        Progress x.ram (view f).ram) ∧ Direct.SysTransition.kernelCode f.cpu.CS) := by
  have lo := env.lo
  have hi := env.hi
  have st : SysRead.Stack t := ⟨lo,by omega⟩
  obtain ⟨n,pos,plan⟩ := SysTransition.readTrapPlanK (C := C) (sig := sig) (j := j) he ready seg Ci
    inn.call st inn.ctx ⟨inn.tables.boot,inn.pool,inn.tables.files,inn.tables.balanced,
      inn.tables.ends⟩ inn.arg (by decide) kc
  refine ⟨n,pos,plan.weaken ?_⟩
  intro _ f ⟨res,code⟩
  obtain ⟨tr,z,post,pcz,regs,mem⟩ := TrapResult.split res
  have keep : Direct.HighCert.Backing (view d).ram (view f).ram := tr.2.2.2.2.2.1
  have rg (j : Nat) (hj : j < 32) : (view f).regs[j] = z.regs[j] := by rw [regs]
  have back := post.back
  have ab := effectAbove st post.effect
  have files := filesAfter st post inn.tables inn.pool
  have ctxz := residentAfter st post inn.ctx
  have chanF : Progress x.ram (view f).ram :=
    (chan.trans ⟨post.channels st,readMotion st post⟩).trans
      (Progress.records (mem.mono fun _ hp => Direct.FsRun.Records.input hp))
  refine ⟨⟨tr,⟨pcz.trans back.pc,(rg 4 (by decide)).trans back.sp,
    (rg 3 (by decide)).trans (back.bx.trans inn.bx),(rg 5 (by decide)).trans (back.bp.trans inn.bp),
    (rg 12 (by decide)).trans (back.r12.trans inn.r12),
    (rg 13 (by decide)).trans (back.r13.trans inn.r13),
    (rg 14 (by decide)).trans (back.r14.trans inn.r14),
    (rg 15 (by decide)).trans (back.r15.trans inn.r15),
    inn.above.trans ((ab.mono fun q hq => hq.1).trans (mem.mono fun q hq =>
      stackInput (by have := hq.1.1; omega) hq.1.2)),
    inn.unt.trans ((post.untouched.mono fun q hq => Untouched.read hq).trans
      (mem.mono fun q hq => hq.1)),
    ⟨ctxz.layout.frame (mem.mono fun _ => layoutIn),ctxz.tree.frame (mem.mono fun _ => pagesIn),
      fun p hp => keep p (inn.ctx.backed p hp),fun p hp => keep p (inn.ctx.present p hp)⟩,
    files.1.frame (mem.mono fun _ hp => Direct.FsRun.Records.input hp),inn.pool.keep keep⟩,chanF⟩,code⟩

end Kernel.Proofs.Direct.SlotModel.VectorIO.RegularRead
