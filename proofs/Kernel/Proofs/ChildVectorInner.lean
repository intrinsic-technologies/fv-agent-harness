import Kernel.Proofs.ChildVectorCall

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.Child
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ChildVector
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

structure AfterScalar (i : Fin 16) (a : PlatformState) (t : Addr) (d f : PlatformState) : Prop where
  stack : Frame (Kept56 t) d.cpu.external f.cpu.external
  pipe : ∀ p, selected16 a.cpu.external i (view a).regs[6] p true →
    Progress (view d) (view f) p ∧ Frame (UserState.Reads i) d.cpu.external f.cpu.external

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i : Fin 16} {t acc : Addr} {u j k : Nat} {y : View} {a d : PlatformState}

def Scalar (rows : Recording) : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {a : PlatformState} {i : Fin 16} {sp ret : Addr} {j : Nat},
    EnvValid c6iMetalLayout e → valid w → DwordCompare.Write.Source w i sp ret (view a) →
    HighCert.Ready w e a → Trap.Segments a → Direct.SysTransition.kernelCode a.cpu.CS →
    ∃ n, 0 < n ∧ Resume.PlanCost e sig
      (fun t b c o => ChildData.VisitRows w e sig j a i sp ret t b c o ∧ rows.extra w e sig i j a t b c o)
      n j a (fun _ c => HighCert.TrapResult NoDev w e a
        (DwordCompare.Write.RawPost w (view a) i sp ret) c ∧ Direct.SysTransition.kernelCode c.cpu.CS)

theorem innerPlan (rows : Recording) (calls : Scalar rows) (data : ChildData.StoreData)
    (he : EnvValid c6iMetalLayout e) (env : Env i t (view a))
    (ready : HighCert.Ready w e d) (seg : Trap.Segments d)
    (inn : WInner w i t (view a) y (view d)) (fd : (view d).regs[6] = (view a).regs[6])
    (cur : AtScalar i a t k acc (view d))
    (path : Span e sig (rows.check w e sig i u a) u a j d)
    (kc : Direct.SysTransition.kernelCode d.cpu.CS) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (rows.check w e sig i u a) n j d
      (fun _ f => (Trail w e d f ∧ WBack w i t (view a) y (view f)) ∧
        Direct.SysTransition.kernelCode f.cpu.CS ∧ AfterScalar i a t d f) := by
  have lo := env.lo
  have hi := env.hi
  obtain ⟨n,pos,plan⟩ := calls (sig := sig) (j := j) he ready.world inn.src ready seg kc
  refine ⟨n,pos,(plan.map (Q := rows.check w e sig i u a)
    fun _ _ _ _ _ step => ⟨cur.edge data inn.src fd inn.chan path step.1,
      rows.prior (path.map (Q := rows.extra w e sig i u a) fun _ _ _ _ _ seen => seen.2) step.2⟩).weaken ?_⟩
  intro _ f ⟨res,code⟩
  have tr := (TrapResult.split res).1
  obtain ⟨_,_,_,_,_,_,z,out,rel,stable⟩ := res
  have pcz := rel.pc
  have regs := rel.regs
  have mem : Frame Inputs z.ram (view f).ram :=
    rel.mem.mono fun _ hp => Direct.HighCert.Support.inputs _ hp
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
  have finish : AfterScalar i a t d f := by
    refine ⟨(caller.mono fun _ hp => callIn hp.1).trans
      (mem.mono fun _ hp => stackInput (by have := hp.1.1; omega) hp.1.2),?_⟩
    intro p sel
    have chosen := selectedForward (x := view a) (y := view d) inn.chan fd sel
    have low := selectedLow chosen out
    refine ⟨?_,(scalarReads inn.src low).trans (UserImage.reads_frame ready.world stable i)⟩
    have count := ProcessPipeCall.countKeep (mem.mono fun _ hp => Direct.FsRun.Records.input hp) p
    unfold Progress
    rw [rg 0 (by decide),count]
    exact scalarProgress inn.src chosen low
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
      Direct.FsRun.Records.input (Direct.FsRun.TableBytes.records hp))))⟩,code,finish⟩
  rw [rg 4 (by decide),abi.sp,e64]

end Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.Child
