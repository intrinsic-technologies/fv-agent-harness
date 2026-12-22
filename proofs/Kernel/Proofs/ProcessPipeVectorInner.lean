import Kernel.Proofs.ProcessPipeVectorEnter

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

def InnerRead : Prop :=
  ∀ {w e sig C i s ret a} {x : View} {j : Nat}, EnvValid c6iMetalLayout e → HighCert.Ready w e a →
    Trap.Segments a → (C → i ≠ 0) → SysRead.Caller s ret (view a) → SysRead.Stack s →
    SysRead.Resident a.cpu.external i → SysRead.Files w a.cpu.external →
    (view a).regs[7] = Transport.proc KernelLinkMap.pinned i → ret ≠ 0x202520 →
    Direct.SysTransition.kernelCode a.cpu.CS → Direct.FsRun.SameChannels x.ram (view a).ram →
    (view a).regs[6] = x.regs[6] →
    ∃ n, 0 < n ∧ Resume.PlanCost e sig
      (CheckAt w e sig C (UserCopy.Bulk.slotStores true i) i x false j a) n j a
      (fun _ c => HighCert.TrapResult NoDev w e a (SysRead.Post i s ret (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS)

def InnerWrite : Prop :=
  ∀ {w e sig C i sp ret a} {x : View} {j : Nat}, EnvValid c6iMetalLayout e → (C → i ≠ 0) →
    DwordCompare.Write.Source w i sp ret (view a) → HighCert.Ready w e a →
    Trap.Segments a → Direct.SysTransition.kernelCode a.cpu.CS →
    Direct.FsRun.SameChannels x.ram (view a).ram → (view a).regs[6] = x.regs[6] →
    ∃ n, 0 < n ∧ Resume.PlanCost e sig
      (CheckAt w e sig C (HighCopy.PoolLog w) i x true j a) n j a
      (fun _ c => HighCert.TrapResult NoDev w e a (DwordCompare.Write.RawPost w (view a) i sp ret) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS)

section
variable (readBody : InnerRead)
include readBody

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {i : Fin 16} {t ret acc : Addr} {k n j : Nat} {x y z : View} {a c d : PlatformState}

theorem innerPlanS (he : EnvValid c6iMetalLayout e) (env : Env i t x) (Ci : C → i ≠ 0)
    (ready : HighCert.Ready w e d) (seg : Trap.Segments d)
    (entry : ReadEntry w i t x y (view d)) (kc : Direct.SysTransition.kernelCode d.cpu.CS)
    (chan : Direct.FsRun.SameChannels x.ram (view d).ram) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (CheckAt w e sig C (UserCopy.Bulk.slotStores true i) i x false j d) n j d
      (fun _ f => (Trail w e d f ∧ Back w i t x y (view f) ∧
        Direct.FsRun.SameChannels x.ram (view f).ram) ∧ Direct.SysTransition.kernelCode f.cpu.CS) := by
  obtain ⟨inn,fd⟩ := entry
  have lo := env.lo
  have hi := env.hi
  have st : SysRead.Stack t := ⟨lo,by omega⟩
  obtain ⟨n,pos,plan⟩ := readBody (C := C) (sig := sig) (j := j) he ready seg Ci
    inn.call st inn.ctx ⟨inn.tables.boot,inn.pool,inn.tables.files,inn.tables.balanced,
      inn.tables.ends⟩ inn.arg (by decide) kc chan fd
  refine ⟨n,pos,plan.weaken ?_⟩
  intro _ f ⟨res,code⟩
  obtain ⟨tr,z,post,pcz,regs,mem⟩ := TrapResult.split res
  have keep : Direct.HighCert.Backing (view d).ram (view f).ram := tr.2.2.2.2.2.1
  have rg (j : Nat) (hj : j < 32) : (view f).regs[j] = z.regs[j] := by rw [regs]
  have back := post.back
  have ab := effectAbove st post.effect
  have files := filesAfter st post inn.tables inn.pool
  have ctxz := residentAfter st post inn.ctx
  have chanF : Direct.FsRun.SameChannels x.ram (view f).ram :=
    chan.trans ((post.channels st).trans (Direct.FsRun.TableBytes.channels (mem.mono fun _ hp =>
      Direct.FsRun.Records.input (Direct.FsRun.TableBytes.records hp))))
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

end

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {i : Fin 16} {t ret acc : Addr} {k n j : Nat} {x y z : View} {a c d : PlatformState}

open Writev in
theorem innerPlanW (he : EnvValid c6iMetalLayout e) (env : Env i t x) (Ci : C → i ≠ 0)
    (calls : InnerWrite) (ready : HighCert.Ready w e d) (seg : Trap.Segments d)
    (entry : WriteEntry w i t x y (view d)) (kc : Direct.SysTransition.kernelCode d.cpu.CS) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (CheckAt w e sig C (HighCopy.PoolLog w) i x true j d) n j d
      (fun _ f => (Trail w e d f ∧ WBack w i t x y (view f)) ∧
        Direct.SysTransition.kernelCode f.cpu.CS) := by
  obtain ⟨inn,fd⟩ := entry
  have lo := env.lo
  have hi := env.hi
  obtain ⟨n,pos,plan⟩ := calls (C := C) (sig := sig) (j := j) he Ci
    inn.src ready seg kc inn.chan fd
  refine ⟨n,pos,plan.weaken ?_⟩
  intro _ f ⟨res,code⟩
  obtain ⟨tr,z,out,pcz,regs,mem⟩ := TrapResult.split res
  have keep : Direct.HighCert.Backing (view d).ram (view f).ram := tr.2.2.2.2.2.1
  have rg (j : Nat) (hj : j < 32) : (view f).regs[j] = z.regs[j] := by rw [regs]
  obtain ⟨v,abi⟩ := DwordCompare.Write.RawPost.abi out
  have keptW := DwordCompare.Write.RawPost.kept inn.src out
  have caller := DwordCompare.Write.RawPost.caller inn.src out
  have driver := DwordCompare.Write.RawPost.driver inn.src out
  have tabs := DwordCompare.Write.RawPost.tables inn.src out
  have e64 : t - 48 + 80 + 32 = t + 64 := by bv_omega
  have e112 : (t - 48 + 112 : Addr).toNat = t.toNat + 64 := by
    rw [show t - 48 + 112 = t + 64 by bv_omega]
    exact addr_sum _ 64 (by omega)
  have callIn {q : Addr} (hq : t.toNat + 64 ≤ q.toNat ∧ q.toNat < 0x1240000) :
      DwordCompare.Write.CallerWindow (t-48) q := by
    unfold DwordCompare.Write.CallerWindow
    rw [e112]
    exact hq
  refine ⟨⟨tr,pcz.trans abi.pc,?_,(rg 3 (by decide)).trans (abi.bx.trans inn.bx),
    (rg 5 (by decide)).trans (abi.bp.trans inn.bp),(rg 12 (by decide)).trans (abi.r12.trans inn.r12),
    (rg 13 (by decide)).trans (abi.r13.trans inn.r13),(rg 14 (by decide)).trans (abi.r14.trans inn.r14),
    (rg 15 (by decide)).trans (abi.r15.trans inn.r15),
    inn.above.trans ((caller.mono fun q hq => callIn hq.1).trans
      (mem.mono fun q hq => stackInput (by have := hq.1.1; omega) hq.1.2)),
    inn.kept.trans ((keptW.mono fun q hq => hq.2).trans (mem.mono fun q hq => hq.1)),
    inn.drv.trans (driver.trans (mem.mono fun q hq => driverIn hq)),
    inn.high.trans ((caller.mono fun q hq => callIn ⟨by have := hq.1; omega,hq.2⟩).trans
      (mem.mono fun q hq => stackInput (by have := hq.1; omega) hq.2)),
    inn.io.keep ((keptW.mono fun q hq => .inl (by
        rcases hq with hq | hq
        · unfold Window at hq; omega
        · have := layoutLow hq; omega)).trans (mem.mono fun q hq => by
        rcases hq with hq | hq
        · unfold Window at hq; exact .inr (.inr (.inl ⟨by omega,by omega⟩))
        · exact layoutIn hq)) fun q _ hq => keep q hq,
    inn.src.tree.frame ((keptW.mono fun q hq => .inr (by
        have := BootPT.slot_bounds i
        unfold SlotInit.pages Window at hq
        unfold BootPT.area
        omega)).trans (mem.mono fun q hq => pagesIn hq)),
    fun p hp => keep p (inn.src.present p hp),
    tabs.1.frame (mem.mono fun _ hp => Direct.FsRun.Records.input hp),
    inn.chan.trans (tabs.2.trans (Direct.FsRun.TableBytes.channels (mem.mono fun _ hp =>
      Direct.FsRun.Records.input (Direct.FsRun.TableBytes.records hp))))⟩,code⟩
  rw [rg 4 (by decide),abi.sp,e64]

end Kernel.Proofs.Direct.SlotModel.VectorIO.Attributed
