import Kernel.Proofs.ChildVectorInner

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.Child
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ChildVector
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

def Exit (w : InitialWorld) (i : Fin 16) (t ret : Addr) (a g : PlatformState) : Prop :=
  WAtExit w t ret (view a) (view g) ∧ ∀ z, Original i z a →
    (view g).regs[12] = DwordCompare.Write.block →
    ∀ p, selected16 a.cpu.external i (view a).regs[6] p true →
      PrepCopy.Pipe.count g.cpu.external p = PrepCopy.Pipe.count a.cpu.external p

def RoundEnd (w : InitialWorld) (i : Fin 16) (t ret : Addr) (a : PlatformState)
    (k : Nat) (g : PlatformState) : Prop :=
  (∃ acc', WRound w i t ret (view a) (k+1) acc' (view g) ∧ AtHead i a t (k+1) acc' g) ∨
    Exit w i t ret a g

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i : Fin 16} {t ret acc : Addr} {u j k : Nat} {a d f : PlatformState}

theorem postPlan (rows : Recording)
    (he : EnvValid c6iMetalLayout e) (env : Env i t (view a)) (small : (view a).regs[1].toNat ≤ 16)
    (ready : HighCert.Ready w e f) (seg : Trap.Segments f) {y : View}
    (r : WRound w i t ret (view a) k acc y) (bk : WBack w i t (view a) y (view f))
    (cur : AtScalar i a t k acc (view d))
    (arg : (view d).regs[1] = memLoad y.ram (t+64 + bump (16*k) + 8) 64)
    (after : AfterScalar i a t d f) (kc : Direct.SysTransition.kernelCode f.cpu.CS) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (rows.check w e sig i u a) n j f
      (fun _ g => (Trail w e f g ∧ RoundEnd w i t ret a k g) ∧
        Direct.SysTransition.kernelCode g.cpu.CS) := by
  have lo := env.lo
  have hi := env.hi
  have lt := r.lt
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
  have reg13 := bk.r13.trans r.r13
  let Safe : Addr → Prop := fun v => ∀ z, Original i z a → v = DwordCompare.Write.block →
    ∀ p, selected16 a.cpu.external i (view a).regs[6] p true →
      PrepCopy.Pipe.count f.cpu.external p = PrepCopy.Pipe.count a.cpu.external p
  have pickSafe : Safe (pick (view f).regs[13] (view f).regs[0]) := by
    intro z orig block p sel
    rw [reg13] at block
    obtain ⟨_,_,h⟩ := cur z orig p sel
    exact ChildVector.Cursor.blocked (x := view d) (y := view f) h (after.pipe p sel).1 block
  have addSafe (free : (view f).regs[0] ≠ DwordCompare.Write.block)
      (pos : (view f).regs[0].msb = false) : Safe ((view f).regs[13] + (view f).regs[0]) := by
    intro z orig block p sel
    rw [reg13] at block
    obtain ⟨_,_,h⟩ := cur z orig p sel
    exact False.elim (ChildVector.Cursor.add_ne_block (x := view d) (y := view f) h
      (after.pipe p sel).1 free pos block)
  have finish {v : Addr} {Q : View → Prop} (sub : ∀ z, Q z → Out v (view f) z)
      (safe : Safe v) {g : PlatformState} (res : HighCert.TrapResult NoDev w e f Q g)
      (stable : Retained f g) : Trail w e f g ∧ RoundEnd w i t ret a k g := by
    obtain ⟨tr,z,q,pcz,regs,mem⟩ := TrapResult.split res
    have out := sub z q
    rw [out.ram] at mem

    have fr : Frame (Kept56 t) y.ram (view g).ram :=
      bk.above.trans (mem.mono fun q hq => stackInput (by have := hq.1.1; omega) hq.1.2)
    have stopped : ∀ z, Original i z a → (view g).regs[12] = DwordCompare.Write.block →
        ∀ p, selected16 a.cpu.external i (view a).regs[6] p true →
          PrepCopy.Pipe.count g.cpu.external p = PrepCopy.Pipe.count a.cpu.external p := by
      intro z0 orig block p sel
      rw [regs,out.r12] at block
      exact (stable.count p).trans (safe z0 orig block p sel)
    refine ⟨tr,.inr ⟨⟨pcz.trans out.pc,?_,env.savesIn fr r.words,
      bk.kept.trans (mem.mono fun _ hp => hp.1),bk.drv.trans (mem.mono fun _ hp => driverIn hp),
      bk.high.trans (mem.mono fun _ hp => stackInput (by have := hp.1; omega) hp.2),
      bk.tables.frame (mem.mono fun _ hp => Direct.FsRun.Records.input hp),
      bk.chan.trans (Direct.FsRun.TableBytes.channels (mem.mono fun _ hp =>
        Direct.FsRun.Records.input (Direct.FsRun.TableBytes.records hp)))⟩,stopped⟩⟩
    rw [regs]
    exact out.sp.trans bk.sp
  by_cases hv : (view f).regs[0] = 0x4000000000000000
  · exact ⟨_,by decide,(ChildVector.stackPlan (u := u) (a := a) (i := i) (j := j) rows he ready seg kc (blockedK bk.pc hv)).weaken
      fun hh => ⟨finish (fun _ q => q) pickSafe hh.1 hh.2.2,hh.2.1⟩⟩
  by_cases neg : (view f).regs[0].msb = true
  · exact ⟨_,by decide,(ChildVector.stackPlan (u := u) (a := a) (i := i) (j := j) rows he ready seg kc
      (failedK bk.pc hv neg)).weaken fun hh => ⟨finish (fun _ q => q) pickSafe hh.1 hh.2.2,hh.2.1⟩⟩
  have pos : (view f).regs[0].msb = false := by simpa using neg
  by_cases short : (view f).regs[0].toNat < (memLoad y.ram (t+64 + bump (16*k) + 8) 64).toNat
  · exact ⟨_,by decide,(ChildVector.stackPlan (u := u) (a := a) (i := i) (j := j) rows he ready seg kc
      (shortK bk.pc hv pos len rd short)).weaken fun hh => ⟨finish (fun _ q => q) (addSafe hv pos) hh.1 hh.2.2,hh.2.1⟩⟩
  have ge : (memLoad y.ram (t+64 + bump (16*k) + 8) 64).toNat ≤ (view f).regs[0].toNat := by
    omega
  by_cases rest : (view f).regs[3] - 1 = 0
  · exact ⟨_,by decide,(ChildVector.stackPlan (u := u) (a := a) (i := i) (j := j) rows he ready seg kc
      (lastK bk.pc hv pos len rd ge rest)).weaken fun hh => ⟨finish (fun _ q => q) (addSafe hv pos) hh.1 hh.2.2,hh.2.1⟩⟩
  refine ⟨_,by decide,(ChildVector.stackPlan (u := u) (a := a) (i := i) (j := j) rows he ready seg kc
    (moreK bk.pc hv pos len rd ge rest)).weaken fun {_ g} hh => ?_⟩
  obtain ⟨res,code,stable⟩ := hh
  obtain ⟨tr,z,nx,pcz,regs,mem⟩ := TrapResult.split res
  rw [nx.ram] at mem
  have keep : Direct.HighCert.Backing (view f).ram (view g).ram := tr.2.2.2.2.2.1
  have rg (j : Nat) (hj : j < 32) : (view g).regs[j] = z.regs[j] := by rw [regs]
  have fr : Frame (Kept56 t) y.ram (view g).ram :=
    bk.above.trans (mem.mono fun q hq => stackInput (by have := hq.1.1; omega) hq.1.2)
  have b320 : (t+320).toNat = t.toNat+320 := addr_sum _ 320 (by omega)
  have fdin : Inside (Kept56 t) (t+320) (64/8) :=
    ⟨by omega,by omega,fun p l u => env.kept56 (by omega) (by omega)⟩
  have rest' : (view a).regs[1] - bump k - 1 ≠ 0 := by
    rw [bk.bx,r.bx] at rest
    exact rest
  have head : AtHead i a t (k+1) (view g).regs[13] g := by
    intro z0 orig p sel
    obtain ⟨_,_,h⟩ := cur z0 orig p sel
    obtain ⟨pr,read⟩ := after.pipe p sel
    have ge' : (view d).regs[1].toNat ≤ (view f).regs[0].toNat := by
      rw [arg]
      exact ge
    have advanced := ChildVector.Cursor.advance (x := view d) (y := view f) h
      env after.stack read pr hv pos ge'
    rw [rg 13 (by decide),nx.r13,reg13]
    have above : Frame (Kept56 t) (view f).ram (view g).ram :=
      mem.mono fun q hq => stackInput (by have := hq.1.1; omega) hq.1.2
    exact ⟨_,_,advanced.transport env above (stable.count p)
      (stable.reads (mem.mono fun _ hp => Inputs.tables hp) i)⟩
  refine ⟨⟨tr,.inl ⟨(view g).regs[13],⟨⟨pcz.trans nx.pc,?_,?_,?_⟩,?_,?_,rfl,?_,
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
      Direct.FsRun.Records.input (Direct.FsRun.TableBytes.records hp)))⟩,head⟩⟩,code⟩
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

end Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.Child
