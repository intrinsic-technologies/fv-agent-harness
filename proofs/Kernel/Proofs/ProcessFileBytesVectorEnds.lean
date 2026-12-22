import Kernel.Proofs.ProcessFileBytesVectorStack

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Writev
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open ProcessFileBytes.Vector (stack Prior)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {i : Fin 16} {t : Addr} {j : Nat} {x : View} {a c : PlatformState}

theorem byteInvalid (he : EnvValid c6iMetalLayout e) (h : Caller t 0x200cae (view a))
    (env : Env i t (view a)) (bad : 17 ≤ (view a).regs[1].toNat)
    (ready : HighCert.Ready w e a) (seg : Trap.Segments a)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS) :
    ∃ n, Resume.PlanCost e sig Prior n j a (fun _ g =>
      g.cpu.CPL = 0 ∧ g.cpu.RIP = 0x200cae ∧ ¬ 0 < (view g).regs[0].toInt) := by
  have lo := env.lo
  have hi := env.hi
  refine ⟨_,(stack (j := j) he ready seg kc
    (File.Sites.invalidK h (by omega) (by omega) bad)).weaken ?_⟩
  rintro _ g ⟨res,_⟩
  obtain ⟨tr,z,ex,pcz,regs,_⟩ := TrapResult.split res
  exact ⟨tr.1.core.priv,pcz.trans ex.pc,by rw [regs,ex.result]; decide⟩

theorem byteExit (he : EnvValid c6iMetalLayout e) (h : Caller t 0x200cae x)
    (ready : HighCert.Ready w e c) (seg : Trap.Segments c)
    (kc : Direct.SysTransition.kernelCode c.cpu.CS) (ex : WAtExit w t 0x200cae x (view c)) :
    Resume.PlanCost e sig Prior 9 j c (fun _ g =>
      g.cpu.CPL = 0 ∧ g.cpu.RIP = 0x200cae ∧ (view g).regs[0] = (view c).regs[12]) := by
  refine (stack (j := j) he ready seg kc (File.Sites.finish h ex.pc ex.sp ex.words)).weaken ?_
  rintro _ g ⟨res,_⟩
  obtain ⟨tr,z,out,pcz,regs,_⟩ := TrapResult.split res
  exact ⟨tr.1.core.priv,pcz.trans out.pc,by rw [regs,out.result]⟩

theorem byteBegin (he : EnvValid c6iMetalLayout e) (env : Env i t x) (_small : x.regs[1].toNat ≤ 16)
    (ready : HighCert.Ready w e c) (seg : Trap.Segments c)
    (cp : WCopied w i t 0x200cae x (view c)) (kc : Direct.SysTransition.kernelCode c.cpu.CS) :
    ∃ n, Resume.PlanCost e sig Prior n j c (fun _ d =>
      Trail w e c d ∧ Direct.SysTransition.kernelCode d.cpu.CS ∧
      (((view c).regs[0] = 0 ∧ Frame (ProcessPipeVector.Outside w) c.cpu.external d.cpu.external ∧
          WRound w i t 0x200cae x 0 0 (view d)) ∨
        (WAtExit w t 0x200cae x (view d) ∧ ¬ 0 < (view d).regs[12].toInt))) := by
  have lo := env.lo
  have hi := env.hi
  let done : Resume.Post := fun _ d =>
    Trail w e c d ∧ Direct.SysTransition.kernelCode d.cpu.CS ∧
    (((view c).regs[0] = 0 ∧ Frame (ProcessPipeVector.Outside w) c.cpu.external d.cpu.external ∧
        WRound w i t 0x200cae x 0 0 (view d)) ∨
      (WAtExit w t 0x200cae x (view d) ∧ ¬ 0 < (view d).regs[12].toInt))
  have stop {n : Nat} (cert : StackCopy.Files.SCertU n (view c) (File.Early (view c))) :
      Resume.PlanCost e sig Prior n j c done := by
    refine (stack (j := j) he ready seg kc cert).weaken ?_
    rintro _ d ⟨res,code⟩
    obtain ⟨tr,exit⟩ := exitFromW env cp (fun _ q => q.1) res
    obtain ⟨_,z,⟨_,_,bad⟩,_,regs,_⟩ := TrapResult.split res
    exact ⟨tr,code,.inr ⟨exit,by rw [regs]; exact bad⟩⟩
  by_cases r : (view c).regs[0] = 0
  rotate_left
  · exact ⟨_,stop (File.fault cp.pc r)⟩
  by_cases n : (view c).regs[3] = 0
  · exact ⟨_,stop (File.empty cp.pc r n)⟩
  refine ⟨_,(stack (j := j) he ready seg kc
    (File.Sites.loopK cp.pc r n cp.bp)).weaken fun {_ d} hh => ?_⟩
  obtain ⟨res,code⟩ := hh
  obtain ⟨tr,z,⟨zpc,z14,z13,z12,zkeep,zram⟩,pcz,regs,mem,stable⟩ := File.splitResult res
  rw [zram] at mem stable
  have keep : Direct.HighCert.Backing (view c).ram (view d).ram := tr.2.2.2.2.2.1
  have rg (k : Nat) (hk : k < 32) : (view d).regs[k] = z.regs[k] := by rw [regs]
  have fr : Frame (Kept56 t) (view c).ram (view d).ram :=
    mem.mono fun q hq => stackInput (by have := hq.1.1; omega) hq.1.2
  have b320 : (t+320).toNat = t.toNat+320 := addr_sum _ 320 (by omega)
  have fdin : Inside (Kept56 t) (t+320) (64/8) :=
    ⟨by omega,by omega,fun p l u => env.kept56 (by omega) (by omega)⟩
  have pos : 0 < x.regs[1].toNat := by
    rw [← cp.bx]
    rcases Nat.eq_zero_or_pos (view c).regs[3].toNat with h0 | h0
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) n
    · exact h0
  have r0 : WRound w i t 0x200cae x 0 0 (view d) := by
    refine ⟨⟨pcz.trans zpc,?_,?_,?_⟩,?_,(rg 12 (by decide)).trans z12,
      (rg 13 (by decide)).trans z13,?_,pos,env.savesIn fr cp.words,
      by rw [fr.load fdin]; exact cp.fd,cp.kept.trans (mem.mono fun _ hp => hp.1),
      cp.drv.trans (mem.mono fun _ hp => driverIn hp),
      cp.high.trans (mem.mono fun _ hp => stackInput (by have := hp.1; omega) hp.2),
      cp.io.keep (mem.mono fun q hq => by
        rcases hq with hq | hq
        · unfold Window at hq; exact .inr (.inr (.inl ⟨by omega,by omega⟩))
        · exact layoutIn hq) fun q _ hq => keep q hq,
      cp.tree.frame (mem.mono fun _ => pagesIn),fun p hp => keep p (cp.present p hp),
      cp.tables.frame (mem.mono fun _ hp => Direct.FsRun.Records.input hp),
      cp.chan.trans (Direct.FsRun.TableBytes.channels (mem.mono fun _ hp =>
        Direct.FsRun.Records.input (Direct.FsRun.TableBytes.records hp)))⟩
    · rw [rg 4 (by decide),zkeep 4 (by decide) (by decide)]
      exact cp.sp
    · rw [rg 5 (by decide),zkeep 5 (by decide) (by decide)]
      exact cp.bp
    · rw [rg 14 (by decide),z14,show bump (16*0) = 0 from rfl]
      bv_omega
    · rw [rg 3 (by decide),zkeep 3 (by decide) (by decide),cp.bx,show bump 0 = 0 from rfl]
      simp
    · rw [rg 15 (by decide),zkeep 15 (by decide) (by decide)]
      exact cp.r15
  exact ⟨tr,code,.inl ⟨r,stable.mono (fun _ hp => hp.1),r0⟩⟩

end Kernel.Proofs.Direct.SlotModel.VectorIO.Writev
