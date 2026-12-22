import Kernel.Proofs.ProcessFileBytesVectorStack

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Writev
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open ProcessFileBytes.Vector (stack Prior)
open ProcessPipeVector (finishValue)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {i : Fin 16} {t ret acc : Addr} {k j : Nat} {x y : View} {f : PlatformState}

theorem bytePost (he : EnvValid c6iMetalLayout e) (env : Env i t x) (small : x.regs[1].toNat ≤ 16)
    (ready : HighCert.Ready w e f) (seg : Trap.Segments f)
    (r : WRound w i t ret x k acc y) (bk : WBack w i t x y (view f))
    (count : File.Scalar (view f).regs[0]) (kc : Direct.SysTransition.kernelCode f.cpu.CS) :
    ∃ n, Resume.PlanCost e sig Prior n j f (fun _ g =>
      Trail w e f g ∧ Direct.SysTransition.kernelCode g.cpu.CS ∧
      Frame (ProcessPipeVector.Outside w) f.cpu.external g.cpu.external ∧
      (((view f).regs[0].msb = false ∧
          WRound w i t ret x (k+1) (acc + (view f).regs[0]) (view g)) ∨
        (WAtExit w t ret x (view g) ∧ (view g).regs[12] = finishValue acc (view f).regs[0]))) := by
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
  have base : (view f).regs[13] = acc := bk.r13.trans r.r13
  have finish {v : Addr} {n : Nat} (cert : StackCopy.Files.SCertU n (view f) (Out v (view f)))
      (eq : v = finishValue acc (view f).regs[0]) :
      Resume.PlanCost e sig Prior n j f (fun _ g =>
        Trail w e f g ∧ Direct.SysTransition.kernelCode g.cpu.CS ∧
        Frame (ProcessPipeVector.Outside w) f.cpu.external g.cpu.external ∧
        (((view f).regs[0].msb = false ∧
            WRound w i t ret x (k+1) (acc + (view f).regs[0]) (view g)) ∨
          (WAtExit w t ret x (view g) ∧ (view g).regs[12] = finishValue acc (view f).regs[0]))) := by
    refine (stack (j := j) he ready seg kc cert).weaken ?_
    rintro _ g ⟨res,code⟩
    obtain ⟨tr,z,out,pcz,regs,mem,stable⟩ := File.splitResult res
    rw [out.ram] at mem stable
    have fr : Frame (Kept56 t) y.ram (view g).ram :=
      bk.above.trans (mem.mono fun q hq => stackInput (by have := hq.1.1; omega) hq.1.2)
    refine ⟨tr,code,stable.mono (fun _ hp => hp.1),.inr ⟨⟨pcz.trans out.pc,?_,env.savesIn fr r.words,
      bk.kept.trans (mem.mono fun _ hp => hp.1),bk.drv.trans (mem.mono fun _ hp => driverIn hp),
      bk.high.trans (mem.mono fun _ hp => stackInput (by have := hp.1; omega) hp.2),
      bk.tables.frame (mem.mono fun _ hp => Direct.FsRun.Records.input hp),
      bk.chan.trans (Direct.FsRun.TableBytes.channels (mem.mono fun _ hp =>
        Direct.FsRun.Records.input (Direct.FsRun.TableBytes.records hp)))⟩,?_⟩⟩
    · rw [regs]
      exact out.sp.trans bk.sp
    rw [regs,out.r12,eq]
  by_cases neg : (view f).regs[0].msb = true
  · exact ⟨_,finish (File.Sites.failedK bk.pc count.ne neg)
      (by rw [base,finishValue,ite_eq_left neg])⟩
  have pos : (view f).regs[0].msb = false := by simpa using neg
  have sum : (view f).regs[13] + (view f).regs[0] = finishValue acc (view f).regs[0] := by
    rw [base,finishValue,ite_eq_right neg]
  by_cases short : (view f).regs[0].toNat < (memLoad y.ram (t+64 + bump (16*k) + 8) 64).toNat
  · exact ⟨_,finish (File.Sites.shortK bk.pc count.ne pos len rd short) sum⟩
  have ge := Nat.le_of_not_lt short
  by_cases rest : (view f).regs[3] - 1 = 0
  · exact ⟨_,finish (File.Sites.lastK bk.pc count.ne pos len rd ge rest) sum⟩
  refine ⟨_,(stack (j := j) he ready seg kc
    (File.Sites.moreK bk.pc count.ne pos len rd ge rest)).weaken fun {_ g} hh => ?_⟩
  obtain ⟨res,code⟩ := hh
  obtain ⟨tr,z,nx,pcz,regs,mem,stable⟩ := File.splitResult res
  rw [nx.ram] at mem stable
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
  refine ⟨tr,code,stable.mono (fun _ hp => hp.1),.inl ⟨pos,
    ⟨⟨pcz.trans nx.pc,?_,?_,?_⟩,?_,?_,?_,?_,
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
      Direct.FsRun.Records.input (Direct.FsRun.TableBytes.records hp)))⟩⟩⟩
  · rw [rg 4 (by decide),nx.keep 4 (by decide) (by decide)]
    exact bk.sp
  · rw [rg 5 (by decide),nx.keep 5 (by decide) (by decide),bk.bp]
    exact r.head.bp
  · rw [rg 14 (by decide),nx.r14,r14,nextEntry]
  · rw [rg 3 (by decide),nx.bx,bk.bx,r.bx,nextCount]
  · rw [rg 12 (by decide),nx.keep 12 (by decide) (by decide),bk.r12]
    exact r.r12
  · rw [rg 13 (by decide),nx.r13,base]
  · rw [rg 15 (by decide),nx.keep 15 (by decide) (by decide),bk.r15]
    exact r.r15

end Kernel.Proofs.Direct.SlotModel.VectorIO.Writev
