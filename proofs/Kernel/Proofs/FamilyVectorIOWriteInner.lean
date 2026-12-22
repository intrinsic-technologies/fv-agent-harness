import Kernel.Proofs.FamilyVectorIOWriteRound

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
  {i : Fin 16} {t : Addr} {j : Nat} {x y : View} {d : PlatformState}

structure WBack (w : InitialWorld) (i : Fin 16) (t : Addr) (x : View) (c f : View) : Prop where
  pc : f.pc = 0x202a43
  sp : f.regs[4] = t+64
  bx : f.regs[3] = c.regs[3]
  bp : f.regs[5] = c.regs[5]
  r12 : f.regs[12] = c.regs[12]
  r13 : f.regs[13] = c.regs[13]
  r14 : f.regs[14] = c.regs[14]
  r15 : f.regs[15] = c.regs[15]
  above : Frame (Kept56 t) c.ram f.ram
  kept : Frame SysTransition.WriteInputs x.ram f.ram
  drv : Frame DwordCompare.Write.DriverWindow x.ram f.ram
  high : Frame (HighStack t) x.ram f.ram
  io : DwordCompare.Write.Resources f.ram
  tree : UserState.Tree f.ram i
  present : Direct.Present f.ram
  tables : Direct.FsRun.RuntimeTables w f.ram
  chan : Direct.FsRun.SameChannels x.ram f.ram

theorem innerPlanW (he : EnvValid c6iMetalLayout e) (env : Env i t x) (Ci : C → i ≠ 0)
    (calls : SysTransition.WriteFileCalls) (ready : HighCert.Ready w e d) (seg : Trap.Segments d)
    (inn : WInner w i t x y (view d)) (kc : Direct.SysTransition.kernelCode d.cpu.CS) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (SegCheck w e sig C (HighCopy.PoolLog w) j d) n j d
      (fun _ f => (Trail w e d f ∧ WBack w i t x y (view f)) ∧
        Direct.SysTransition.kernelCode f.cpu.CS) := by
  have lo := env.lo
  have hi := env.hi
  obtain ⟨n,pos,plan⟩ := SysTransition.writeTrapPlanK (C := C) (sig := sig) (k := j) he ready.world Ci
    inn.src (calls ready.world Ci inn.src) ready seg kc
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

end Kernel.Proofs.Direct.SlotModel.VectorIO.Writev
