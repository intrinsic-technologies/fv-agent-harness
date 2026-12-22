import Kernel.Proofs.ProcessPipeVectorFileInner

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.File
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
open Kernel.Proofs.Direct.ProcessPipeVector (Reports Element Earlier finishValue)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

structure Progress (Q : Reports) (w : InitialWorld) (e : PlatformEnv) (i : Fin 16)
    (o : Fin 128) (t : Addr) (a copy : PlatformState) (k : Nat) (acc : Addr) (y : View) :
    Prop where
  table : ProcessPipeVector.Copied w i t a copy
  kept : Frame (Kept56 t) copy.cpu.external y.ram
  bound : acc.toNat ≤ k * 4096
  log : ∃ prev, Earlier Q w e i o t a copy k acc prev ∧
    Frame (ProcessPipeVector.Outside w) prev.cpu.external y.ram

def Logged (Q : Reports) (w : InitialWorld) (e : PlatformEnv) (i : Fin 16)
    (o : Fin 128) (t : Addr) (a b : PlatformState) (v : Addr) : Prop :=
  0 < v.toInt →
    ∃ copy k acc prev d f, ProcessPipeVector.Copied w i t a copy ∧
      Earlier Q w e i o t a copy k acc prev ∧ acc.toNat ≤ k * 4096 ∧
      Element Q w e i o t a copy k prev d f ∧
      v = finishValue acc (view f).regs[0] ∧
      Frame (ProcessPipeVector.Outside w) f.cpu.external b.cpu.external

def End (Q : Reports) (w : InitialWorld) (e : PlatformEnv) (i : Fin 16)
    (o : Fin 128) (t : Addr) (a g : PlatformState) : Prop :=
  WAtExit w t 0x200cae (view a) (view g) ∧ (view g).regs[12] ≠ kBlock ∧
    Logged Q w e i o t a g (view g).regs[12]

def RoundEnd (Q : Reports) (w : InitialWorld) (e : PlatformEnv) (i : Fin 16)
    (o : Fin 128) (t : Addr) (a copy : PlatformState) (k : Nat) (g : PlatformState) : Prop :=
  (∃ acc, WRound w i t 0x200cae (view a) (k+1) acc (view g) ∧
    Progress Q w e i o t a copy (k+1) acc (view g)) ∨ End Q w e i o t a g

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {t acc : Addr} {j k : Nat} {y : View} {a copy prev d f : PlatformState}
  {o : Fin 128} {Q : Reports}

theorem post (he : EnvValid c6iMetalLayout e) (env : Env i t (view a))
    (small : (view a).regs[1].toNat ≤ 16)
    (ready : HighCert.Ready w e f) (seg : Trap.Segments f)
    (r : WRound w i t 0x200cae (view a) k acc y)
    (bk : WBack w i t (view a) y (view f))
    (table : ProcessPipeVector.Copied w i t a copy) (kept : Frame (Kept56 t) copy.cpu.external y.ram)
    (bound : acc.toNat ≤ k * 4096) (prior : Earlier Q w e i o t a copy k acc prev)
    (element : Element Q w e i o t a copy k prev d f)
    (arg : (view d).regs[1] = memLoad y.ram (t+64 + bump (16*k) + 8) 64)
    (count : Scalar (view f).regs[0]) (kc : Direct.SysTransition.kernelCode f.cpu.CS) :
    ∃ n, Resume.PlanCost e sig Prior n j f (fun _ g =>
      (Trail w e f g ∧ RoundEnd Q w e i o t a copy k g) ∧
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
  have room : k < 16 := by omega
  have correct : (view f).regs[13] = acc := bk.r13.trans r.r13
  have finish {v : Addr} {P : View → Prop} (sub : ∀ z, P z → Out v (view f) z)
      (eq : v = finishValue acc (view f).regs[0]) (nb : v ≠ kBlock)
      {g : PlatformState} (res : HighCert.TrapResult NoDev w e f P g) :
      Trail w e f g ∧ RoundEnd Q w e i o t a copy k g := by
    obtain ⟨tr,z,q,pcz,regs,mem,stable⟩ := splitResult res
    have out := sub z q
    rw [out.ram] at mem stable
    have fr : Frame (Kept56 t) y.ram (view g).ram :=
      bk.above.trans (mem.mono fun q hq => stackInput (by have := hq.1.1; omega) hq.1.2)
    have ans : (view g).regs[12] = v := by rw [regs,out.r12]
    refine ⟨tr,.inr ⟨⟨pcz.trans out.pc,?_,env.savesIn fr r.words,
      bk.kept.trans (mem.mono fun _ hp => hp.1),bk.drv.trans (mem.mono fun _ hp => driverIn hp),
      bk.high.trans (mem.mono fun _ hp => stackInput (by have := hp.1; omega) hp.2),
      bk.tables.frame (mem.mono fun _ hp => Direct.FsRun.Records.input hp),
      bk.chan.trans (Direct.FsRun.TableBytes.channels (mem.mono fun _ hp =>
        Direct.FsRun.Records.input (Direct.FsRun.TableBytes.records hp)))⟩,by rw [ans]; exact nb,?_⟩⟩
    · rw [regs]
      exact out.sp.trans bk.sp
    intro _
    exact ⟨copy,k,acc,prev,d,f,table,prior,bound,element,ans.trans eq,stable.mono fun _ h => h.1⟩
  by_cases neg : (view f).regs[0].msb = true
  · have eq : pick (view f).regs[13] (view f).regs[0] =
        finishValue acc (view f).regs[0] := by rw [correct,finishValue,ite_eq_left neg]
    have nb : pick (view f).regs[13] (view f).regs[0] ≠ kBlock := by
      rw [correct]
      exact failed count bound (Nat.le_of_lt room)
    exact ⟨_,(stack (j := j) he ready seg kc
      (Sites.failedK bk.pc count.ne neg)).weaken fun hh =>
        ⟨finish (fun _ q => q) eq nb hh.1,hh.2⟩⟩
  have pos : (view f).regs[0].msb = false := by simpa using neg
  have sum := advance count pos bound room
  have sumEq : (view f).regs[13] + (view f).regs[0] = finishValue acc (view f).regs[0] := by
    rw [correct,finishValue,ite_eq_right neg]
  have sumNe : (view f).regs[13] + (view f).regs[0] ≠ kBlock := by
    rw [correct]
    exact accSmall sum room
  by_cases short : (view f).regs[0].toNat < (memLoad y.ram (t+64 + bump (16*k) + 8) 64).toNat
  · exact ⟨_,(stack (j := j) he ready seg kc
      (Sites.shortK bk.pc count.ne pos len rd short)).weaken fun hh => ⟨finish (fun _ q => q) sumEq sumNe hh.1,hh.2⟩⟩
  have ge : (memLoad y.ram (t+64 + bump (16*k) + 8) 64).toNat ≤ (view f).regs[0].toNat := by
    omega
  by_cases rest : (view f).regs[3] - 1 = 0
  · exact ⟨_,(stack (j := j) he ready seg kc
      (Sites.lastK bk.pc count.ne pos len rd ge rest)).weaken fun hh => ⟨finish (fun _ q => q) sumEq sumNe hh.1,hh.2⟩⟩
  refine ⟨_,(stack (j := j) he ready seg kc
    (Sites.moreK bk.pc count.ne pos len rd ge rest)).weaken fun {_ g} hh => ?_⟩
  obtain ⟨res,code⟩ := hh
  obtain ⟨tr,z,nx,pcz,regs,mem,stable⟩ := splitResult res
  rw [nx.ram] at mem stable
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
  have accEq : (view g).regs[13] = acc + (view f).regs[0] := by
    rw [rg 13 (by decide),nx.r13,correct]
  refine ⟨⟨tr,.inl ⟨_,⟨⟨pcz.trans nx.pc,?_,?_,?_⟩,?_,?_,accEq,?_,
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
      Direct.FsRun.Records.input (Direct.FsRun.TableBytes.records hp)))⟩,⟨table,kept.trans fr,sum,f,prior.next element pos (by rw [arg]; exact ge),
        stable.mono fun _ h => h.1⟩⟩⟩,code⟩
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

end Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.File
