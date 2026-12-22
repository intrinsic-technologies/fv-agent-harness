import Kernel.Proofs.ProcessPipeVectorFileStart

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.File
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
open Kernel.Proofs.Direct.ProcessPipeVector (Reports Supplies Copied Element Earlier finishValue Payload)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {t ret acc : Addr} {j k : Nat} {x y : View} {c d : PlatformState}
  {fd : Fin 32} {o : Fin 128} {Q : Reports}

theorem enter (he : EnvValid c6iMetalLayout e) (env : Env i t x) (small : x.regs[1].toNat ≤ 16)
    (deep : 0x1220070 ≤ t.toNat) (ready : HighCert.Ready w e c) (seg : Trap.Segments c)
    (r : WRound w i t ret x k acc (view c)) (kc : Direct.SysTransition.kernelCode c.cpu.CS) :
    Resume.PlanCost e sig Prior 5 j c
      (fun _ d => (Trail w e c d ∧ WInner w i t x (view c) (view d) ∧
        (view d).regs[6] = x.regs[6]) ∧
        Direct.SysTransition.kernelCode d.cpu.CS ∧
        (view d).regs[2] = memLoad (view c).ram (t+64 + bump (16*k)) 64 ∧
        (view d).regs[1] = memLoad (view c).ram (t+64 + bump (16*k) + 8) 64 ∧
        Frame (ProcessPipeVector.Outside w) c.cpu.external d.cpu.external) := by
  have lo := env.lo
  have hi := env.hi
  have stack : Inside Workspace t 384 :=
    ⟨by omega,by omega,fun p l u => by unfold Workspace; omega⟩
  have entry := entryW r.lt small ⟨lo,hi⟩
  have cert := Sites.callWriteK r.head stack entry (by omega) (by omega)
  refine (File.stack (j := j) he ready seg kc cert).weaken ?_
  intro _ d ⟨res,code⟩
  obtain ⟨tr,y,at₀,pcy,regs,mem,stable⟩ := splitResult res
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
  refine ⟨⟨tr,⟨⟨⟨⟨⟨pcy.trans at₀.pc,proc,?_,?_,?_,by decide⟩,?_,io.data,tree,io.slots i,present⟩,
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
        off q (.inl (by have := recordsLow (Direct.FsRun.TableBytes.records hq); omega))⟩))⟩,
    (rg 6 (by decide)).trans (at₀.fd.trans r.fd)⟩⟩,code,(rg 2 (by decide)).trans at₀.base,
    (rg 1 (by decide)).trans at₀.len,?_⟩
  · rw [rg 4 (by decide),at₀.sp,e56]
  · rw [e32]
    exact ⟨by omega,by omega⟩
  · rw [e56]
    exact fetch
  · exact ⟨by omega,by omega⟩
  · exact Nat.le_trans (by omega) (Nat.le_of_eq b48.symm)
  exact (st.mono fun p hp => off p (by
    have no := hp.2
    unfold StackCopy.KStack at no
    omega)).trans (stable.mono fun _ hp => hp.1)

def SupplyAt (Q : Reports) (t : Addr) : Prop :=
  ∀ {w i o x}, valid w → DwordCompare.Write.Source w i (t-48) 0x202a43 x →
    ProcessFiles.WriteLeaf.Body w (i ≠ 0) i (t-48) 0x202a43 x o (Q w i)

theorem scalarBack (supply : SupplyAt Q t) (he : EnvValid c6iMetalLayout e)
    (env : Env i t x) (choice : Chosen i fd o x)
    (ready : HighCert.Ready w e d) (seg : Trap.Segments d)
    (inn : WInner w i t x y (view d)) (same : (view d).regs[6] = x.regs[6])
    (kc : Direct.SysTransition.kernelCode d.cpu.CS) :
    ∃ n, Resume.PlanCost e sig Prior n j d
      (fun _ f => (Trail w e d f ∧ WBack w i t x y (view f)) ∧
        Direct.SysTransition.kernelCode f.cpu.CS ∧ Scalar (view f).regs[0] ∧
        HighCert.TrapResult NoDev w e d
          (ProcessFiles.WriteLeaf.Result w (view d) i (t-48) 0x202a43 o (Q w i)) f) := by
  have lo := env.lo
  have hi := env.hi
  obtain ⟨n,_,plan⟩ := inner (sig := sig) (j := j) he (choice.move inn.chan same)
    inn.src ready seg kc (supply ready.world inn.src)
  refine ⟨n,plan.weaken ?_⟩
  intro _ f ⟨⟨res,code⟩,bounded,report⟩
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
      Direct.FsRun.Records.input (Direct.FsRun.TableBytes.records hp))))⟩,code,bounded,report⟩
  rw [rg 4 (by decide),abi.sp,e64]

end Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.File
