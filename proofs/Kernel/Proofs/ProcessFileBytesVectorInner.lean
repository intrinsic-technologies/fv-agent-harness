import Kernel.Proofs.ProcessFileBytesScalarEnd
import Kernel.Proofs.ProcessFileBytesVectorStack

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Writev
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open ProcessFileBytes (markedWrite Marked Unwritten)
open ProcessFiles.WriteLeaf (Result Owned Splice)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {i : Fin 16} {t : Addr} {j : Nat} {x y : View} {d f : PlatformState}
    {fd : Fin 32} {o : Fin 128}

private theorem returnFrame (env : Env i t x) (inn : WInner w i t x y (view d))
    (res : HighCert.TrapResult NoDev w e d
      (DwordCompare.Write.RawPost w (view d) i (t-48) 0x202a43) f) :
    Trail w e d f ∧ WBack w i t x y (view f) := by
  have lo := env.lo
  have hi := env.hi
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
  refine ⟨tr,pcz.trans abi.pc,?_,(rg 3 (by decide)).trans (abi.bx.trans inn.bx),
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
      Direct.FsRun.Records.input (Direct.FsRun.TableBytes.records hp))))⟩
  rw [rg 4 (by decide),abi.sp,e64]

theorem byteInner (he : EnvValid c6iMetalLayout e) (env : Env i t x) (choice : File.Chosen i fd o x)
    (ready : HighCert.Ready w e d) (seg : Trap.Segments d)
    (inn : WInner w i t x y (view d)) (same : (view d).regs[6] = x.regs[6])
    (kc : Direct.SysTransition.kernelCode d.cpu.CS) (own : Owned d.cpu.external) :
    ∃ n v, Resume.PlanCost e sig File.Prior n j d (fun l f =>
      Trail w e d f ∧ WBack w i t x y (view f) ∧ Direct.SysTransition.kernelCode f.cpu.CS ∧
      File.Scalar (view f).regs[0] ∧ (view f).regs[0] = v ∧
      Span e sig (Marked w (i ≠ 0) (view d) o v e sig) j d l f ∧
      (∀ r : Unwritten (view d) o v, r.holds f.cpu.external) ∧
      ∃ z, Result w (view d) i (t-48) 0x202a43 o Splice z ∧ z.regs[0] = v ∧
        Direct.HighCert.Matches NoDev z (view f)) := by
  have chosen : File.Chosen i fd o (view d) := choice.move inn.chan same
  obtain ⟨n,v,_,plan⟩ := markedWrite (sig := sig) (k := j) (C := i ≠ 0) ready.world id
    (Trap.handler he) inn.src own ready seg kc chosen.fd chosen.slot chosen.kind
  refine ⟨n,v,(Resume.PlanCost.map (CopyGuard.Caller.PlanCost.history plan) (Q := File.Prior)
    fun _ _ _ _ _ hit => ⟨trivial,hit.1.1.1.1.1.priv.1,hit.2⟩).weaken ?_⟩
  rintro l f ⟨span,_,⟨rd,sg,kept,data,cache,back,z,⟨result,ax⟩,rel,fr⟩,code,last⟩
  obtain ⟨trail,bk⟩ := returnFrame (w := w) (e := e) (f := f) env inn
    ⟨rd,sg,kept,data,cache,back,z,result.raw,rel,fr⟩
  exact ⟨trail,bk,code,by rw [rel.regs]; exact File.scalar result,
    (congrArg (·[0]) rel.regs).trans ax,span,last,z,result,ax,rel⟩

end Kernel.Proofs.Direct.SlotModel.VectorIO.Writev
