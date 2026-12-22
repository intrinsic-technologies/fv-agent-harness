import Kernel.Proofs.ProcessOutVectorCount
import Kernel.Proofs.ProcessOutVectorLoop

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.Counted
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessOutside
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {i : Fin 16} {t ret acc : Addr} {k j : Nat} {x : View} {f : PlatformState}

theorem countStack {J : Addr → UInt8 → Prop} {n : Nat} {b : PlatformState} {Q : View → Prop}
    (he : EnvValid c6iMetalLayout e) (ready : HighCert.Ready w e b)
    (seg : Trap.Segments b) (safe : Direct.HighCert.Protects w J)
    (kc : Direct.SysTransition.kernelCode b.cpu.CS) (cert : StackCopy.SCert n (view b) Q) :
    Resume.PlanCost e sig (OutSeg w e sig C J) n j b
      (fun _ c => HighCert.TrapResult NoDev w e b Q c ∧ Direct.SysTransition.kernelCode c.cpu.CS) :=
  (stackPlanK (C := C) (sig := sig) (j := j) he ready seg safe kc cert).map
    fun _ _ _ _ _ h => ⟨⟨h.1.1,h.1.2.1⟩,h.2⟩

def More (w : InitialWorld) (i : Fin 16) (t ret : Addr) (x : View) (k : Nat) (y : View) : Prop :=
  ∃ v : Addr, v.toNat ≤ 4096 * (k+1) ∧ WRound w i t ret x (k+1) v y

def Stop (w : InitialWorld) (t ret : Addr) (x y : View) : Prop :=
  WAtExit w t ret x y ∧ y.regs[12] ≠ kBlock

omit [Kernel.Proofs.NetworkConfig] in
theorem smallValue {v : Addr} (bound : v.toNat ≤ 65536) : v ≠ kBlock := by
  intro eq
  rw [eq] at bound
  exact (by decide : ¬ kBlock.toNat ≤ 65536) bound

theorem countedPost (he : EnvValid c6iMetalLayout e) (env : Env i t x) (small : x.regs[1].toNat ≤ 16)
    (ready : HighCert.Ready w e f) (seg : Trap.Segments f) {y : View}
    (r : WRound w i t ret x k acc y) (bk : WBack w i t x y (view f))
    (prior : acc.toNat ≤ 4096 * k)
    (count : (view f).regs[0].msb = false → (view f).regs[0].toNat ≤ 4096)
    (kc : Direct.SysTransition.kernelCode f.cpu.CS) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (OutSeg w e sig C (HighCopy.PoolLog w)) n j f
      (fun _ g => (Trail w e f g ∧
        (More w i t ret x k (view g) ∨ Stop w t ret x (view g))) ∧
        Direct.SysTransition.kernelCode g.cpu.CS) := by
  have lo := env.lo
  have hi := env.hi
  have lt := r.lt
  have safe := HighCopy.PoolLog.protects ready.world
  have b64 : (t+64).toNat = t.toNat+64 := addr_sum _ 64 (by omega)
  have bq : (t+64 + bump (16*k)).toNat = t.toNat+64+16*k := by
    rw [show bump (16*k) = BitVec.ofNat 64 (16*k) from rfl,addr_sum _ _ (by omega),b64]
  have bq8 : (t+64 + bump (16*k) + 8).toNat = t.toNat+72+16*k := by
    show (t+64 + bump (16*k) + BitVec.ofNat 64 8).toNat = _
    rw [addr_sum _ 8 (by omega),bq]
    omega
  have r14 : (view f).regs[14] = t+64 + bump (16*k) + 8 := bk.r14.trans r.head.r14
  have qin : Inside (Kept56 t) (t+64 + bump (16*k) + 8) (64/8) :=
    ⟨by omega,by omega,fun p l u => env.kept56 (by omega) (by omega)⟩
  have len : memLoad (view f).ram (view f).regs[14] 64 =
      memLoad y.ram (t+64 + bump (16*k) + 8) 64 := by
    rw [r14]
    exact bk.above.load qin
  have rd : Inside Inputs (view f).regs[14] 8 := by
    rw [r14]
    exact ⟨by omega,by omega,fun p l u => stackInput (by omega) (by omega)⟩
  have finish {v : Addr} {Q : View → Prop} (sub : ∀ z, Q z → Out v (view f) z)
      (nb : v ≠ kBlock) {g : PlatformState} (res : HighCert.TrapResult NoDev w e f Q g) :
      Trail w e f g ∧ (More w i t ret x k (view g) ∨ Stop w t ret x (view g)) := by
    obtain ⟨tr,z,q,pcz,regs,mem⟩ := TrapResult.split res
    have out := sub z q
    rw [out.ram] at mem
    have keep : Direct.HighCert.Backing (view f).ram (view g).ram := tr.2.2.2.2.2.1
    have fr : Frame (Kept56 t) y.ram (view g).ram :=
      bk.above.trans (mem.mono fun q hq => stackInput (by have := hq.1.1; omega) hq.1.2)
    refine ⟨tr,.inr ⟨⟨pcz.trans out.pc,?_,env.savesIn fr r.words,
      bk.kept.trans (mem.mono fun _ hp => hp.1),bk.drv.trans (mem.mono fun _ hp => driverIn hp),
      bk.high.trans (mem.mono fun _ hp => stackInput (by have := hp.1; omega) hp.2),
      bk.tables.frame (mem.mono fun _ hp => Direct.FsRun.Records.input hp),
      bk.chan.trans (Direct.FsRun.TableBytes.channels (mem.mono fun _ hp =>
        Direct.FsRun.Records.input (Direct.FsRun.TableBytes.records hp)))⟩,?_⟩⟩
    · rw [regs]
      exact out.sp.trans bk.sp
    rw [regs,out.r12]
    exact nb
  have cur : (view f).regs[13].toNat ≤ 4096 * k := by
    rw [bk.r13,r.r13]
    exact prior
  have hv : (view f).regs[0] ≠ kBlock := by
    intro eq
    rw [eq] at count
    exact (by decide : ¬ kBlock.toNat ≤ 4096) (count (by decide))
  have picked : pick (view f).regs[13] (view f).regs[0] ≠ kBlock := by
    unfold pick
    split
    · exact hv
    exact smallValue (by omega)
  by_cases neg : (view f).regs[0].msb = true
  · exact ⟨_,by decide,(countStack (C := C) (j := j) he ready seg safe kc
      (failedK bk.pc hv neg)).weaken fun hh => ⟨finish (fun _ q => q) picked hh.1,hh.2⟩⟩
  have pos : (view f).regs[0].msb = false := by simpa using neg
  have sum : ((view f).regs[13] + (view f).regs[0]).toNat ≤ 4096 * (k+1) := by
    rw [BitVec.toNat_add]
    exact Nat.le_trans (Nat.mod_le _ _) (by have := count pos; omega)
  have summed : (view f).regs[13] + (view f).regs[0] ≠ kBlock :=
    smallValue (by omega)
  by_cases short : (view f).regs[0].toNat < (memLoad y.ram (t+64 + bump (16*k) + 8) 64).toNat
  · exact ⟨_,by decide,(countStack (C := C) (j := j) he ready seg safe kc
      (shortK bk.pc hv pos len rd short)).weaken fun hh => ⟨finish (fun _ q => q) summed hh.1,hh.2⟩⟩
  have ge : (memLoad y.ram (t+64 + bump (16*k) + 8) 64).toNat ≤ (view f).regs[0].toNat := by
    omega
  by_cases rest : (view f).regs[3] - 1 = 0
  · exact ⟨_,by decide,(countStack (C := C) (j := j) he ready seg safe kc
      (lastK bk.pc hv pos len rd ge rest)).weaken fun hh => ⟨finish (fun _ q => q) summed hh.1,hh.2⟩⟩
  refine ⟨_,by decide,(countStack (C := C) (j := j) he ready seg safe kc
    (moreK bk.pc hv pos len rd ge rest)).weaken fun {_ g} hh => ?_⟩
  obtain ⟨res,code⟩ := hh
  obtain ⟨tr,z,nx,pcz,regs,mem⟩ := TrapResult.split res
  rw [nx.ram] at mem
  have keep : Direct.HighCert.Backing (view f).ram (view g).ram := tr.2.2.2.2.2.1
  have rg (j : Nat) (hj : j < 32) : (view g).regs[j] = z.regs[j] := by rw [regs]
  have fr : Frame (Kept56 t) y.ram (view g).ram :=
    bk.above.trans (mem.mono fun q hq => stackInput (by have := hq.1.1; omega) hq.1.2)
  have b320 : (t+320).toNat = t.toNat+320 := addr_sum _ 320 (by omega)
  have fdin : Inside (Kept56 t) (t+320) (64/8) :=
    ⟨by omega,by omega,fun p l u => env.kept56 (by omega) (by omega)⟩
  have rest' : x.regs[1] - bump k - 1 ≠ 0 := by
    rw [bk.bx,r.bx] at rest
    exact rest
  refine ⟨⟨tr,.inl ⟨(view g).regs[13],by rw [rg 13 (by decide),nx.r13]; exact sum,
    ⟨pcz.trans nx.pc,?_,?_,?_⟩,?_,?_,rfl,?_,
    moreLeft _ _ lt rest',env.savesIn fr r.words,by rw [fr.load fdin]; exact r.fd,
    bk.kept.trans (mem.mono fun _ hp => hp.1),bk.drv.trans (mem.mono fun _ hp => driverIn hp),
    bk.high.trans (mem.mono fun _ hp => stackInput (by have := hp.1; omega) hp.2),
    bk.io.keep (mem.mono fun q hq => by
        rcases hq with hq | hq
        · unfold Window at hq; exact .inr (.inr (.inl ⟨by omega,by omega⟩))
        · exact layoutIn hq) fun q _ hq => keep q hq,
    bk.tree.frame (mem.mono fun _ => pagesIn),fun p hp => keep p (bk.present p hp),
    bk.tables.frame (mem.mono fun _ hp => Direct.FsRun.Records.input hp),
    bk.chan.trans (Direct.FsRun.TableBytes.channels (mem.mono fun _ hp =>
      Direct.FsRun.Records.input (Direct.FsRun.TableBytes.records hp)))⟩⟩,code⟩
  · rw [rg 4 (by decide),nx.keep 4 (by decide) (by decide)]
    exact bk.sp
  · rw [rg 5 (by decide),nx.keep 5 (by decide) (by decide),bk.bp]
    exact r.head.bp
  · rw [rg 14 (by decide),nx.r14,r14,nextEntry]
  · rw [rg 3 (by decide),nx.bx,bk.bx,r.bx,nextCount]
  · rw [rg 12 (by decide),nx.keep 12 (by decide) (by decide),bk.r12]
    exact r.r12
  · rw [rg 15 (by decide),nx.keep 15 (by decide) (by decide),bk.r15]
    exact r.r15

end Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.Counted
