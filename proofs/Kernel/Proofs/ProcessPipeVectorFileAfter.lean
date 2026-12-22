import Kernel.Proofs.ProcessPipeVectorFileLoop

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.File
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
open Kernel.Proofs.Direct.ProcessPipeVector (Reports)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {t : Addr} {j : Nat} {a c : PlatformState} {fd : Fin 32} {o : Fin 128} {Q : Reports}

def Early (v z : View) : Prop :=
  (z.pc = 0x202a9f ∧ z.regs[4] = v.regs[4] ∧ z.ram = v.ram) ∧
  z.regs[12] ≠ kBlock ∧ ¬ 0 < z.regs[12].toInt

theorem fault {v : View} (pc : v.pc = 0x2029ff) (r : v.regs[0] ≠ 0) :
    StackCopy.Files.SCertU 3 v (Early v) := by
  refine StackCopy.Files.SCertU.bind (m := 0) (Sites.copyCheck pc) fun z h => .done ?_
  exact ⟨⟨by rw [h.1,ite_eq_right r],h.2.2.1 4 (by decide) (by decide),h.2.2.2⟩,
    by rw [h.2.1]; decide,by rw [h.2.1]; decide⟩

theorem empty {v : View} (pc : v.pc = 0x2029ff) (r : v.regs[0] = 0) (n : v.regs[3] = 0) :
    StackCopy.Files.SCertU (3+(2+1)) v (Early v) := by
  refine StackCopy.Files.SCertU.bind (m := 2+1) (Sites.copyCheck pc) fun y1 h1 => ?_
  have p1 : y1.pc = 0x202a0f := by rw [h1.1,ite_eq_left r]
  have b3 : y1.regs[3] = 0 := by rw [h1.2.2.1 3 (by decide) (by decide),n]
  refine StackCopy.Files.SCertU.bind (m := 1) (Sites.countCheck p1) fun y2 h2 => ?_
  have p2 : y2.pc = 0x202a9c := by rw [h2.1,ite_eq_left b3]
  refine StackCopy.Files.SCertU.bind (m := 0) (Sites.noVectors p2) fun z h3 => .done ?_
  refine ⟨⟨h3.1,?_,?_⟩,by rw [h3.2.1]; decide,by rw [h3.2.1]; decide⟩
  · rw [h3.2.2.1 4 (by decide) (by decide),h2.2.1,h1.2.2.1 4 (by decide) (by decide)]
  · rw [h3.2.2.2,h2.2.2,h1.2.2.2]

variable [Kernel.Proofs.NetworkConfig]

theorem after (supply : SupplyAt Q t) (he : EnvValid c6iMetalLayout e)
    (env : Env i t (view a)) (small : (view a).regs[1].toNat ≤ 16)
    (deep : 0x1220070 ≤ t.toNat) (chosen : Chosen i fd o (view a))
    (ready : HighCert.Ready w e c) (seg : Trap.Segments c)
    (cp : WCopied w i t 0x200cae (view a) (view c))
    (kc : Direct.SysTransition.kernelCode c.cpu.CS)
    (copied : (view c).regs[0] = 0 → ProcessPipeVector.Copied w i t a c) :
    ∃ n, Resume.PlanCost e sig Prior n j c (fun _ g =>
      (Trail w e c g ∧ End Q w e i o t a g) ∧ Direct.SysTransition.kernelCode g.cpu.CS) := by
  have lo := env.lo
  have hi := env.hi
  let done : Resume.Post := fun _ g =>
    (Trail w e c g ∧ End Q w e i o t a g) ∧ Direct.SysTransition.kernelCode g.cpu.CS
  have stop {n : Nat} (cert : StackCopy.Files.SCertU n (view c) (Early (view c))) :
      Resume.PlanCost e sig Prior n j c done := by
    refine (stack (sig := sig) (j := j) he ready seg kc cert).weaken ?_
    rintro _ g ⟨res,code⟩
    obtain ⟨tr,exit⟩ := exitFromW env cp (fun _ q => q.1) res
    obtain ⟨_,z,⟨_,ne,bad⟩,_,regs,_⟩ := TrapResult.split res
    refine ⟨⟨tr,exit,by rw [regs]; exact ne,?_⟩,code⟩
    intro pos
    rw [regs] at pos
    exact (bad pos).elim
  by_cases r : (view c).regs[0] = 0
  rotate_left
  · exact ⟨_,stop (fault cp.pc r)⟩
  by_cases n : (view c).regs[3] = 0
  · exact ⟨_,stop (empty cp.pc r n)⟩
  obtain ⟨m,plan⟩ := RunGuardCold.Cost.bindVariable (S := done)
    (stack (sig := sig) (j := j) he ready seg kc (Sites.loopK cp.pc r n cp.bp))
    fun {j' d} hh => by
      obtain ⟨res,code⟩ := hh
      obtain ⟨tr,z,⟨zpc,z14,z13,z12,zkeep,zram⟩,pcz,regs,mem,stable⟩ := splitResult res
      rw [zram] at mem stable
      have keep : Direct.HighCert.Backing (view c).ram (view d).ram := tr.2.2.2.2.2.1
      have rg (k : Nat) (hk : k < 32) : (view d).regs[k] = z.regs[k] := by rw [regs]
      have fr : Frame (Kept56 t) (view c).ram (view d).ram :=
        mem.mono fun q hq => stackInput (by have := hq.1.1; omega) hq.1.2
      have b320 : (t+320).toNat = t.toNat+320 := addr_sum _ 320 (by omega)
      have fdin : Inside (Kept56 t) (t+320) (64/8) :=
        ⟨by omega,by omega,fun p l u => env.kept56 (by omega) (by omega)⟩
      have pos : 0 < (view a).regs[1].toNat := by
        rw [← cp.bx] at small ⊢
        rcases Nat.eq_zero_or_pos (view c).regs[3].toNat with h0 | h0
        · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) n
        · exact h0
      have r0 : WRound w i t 0x200cae (view a) 0 0 (view d) := by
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
      have progress : Progress Q w e i o t a c 0 0 (view d) :=
        ⟨copied r,fr,by decide,c,.start,stable.mono fun _ hp => hp.1⟩
      obtain ⟨n',p'⟩ := loop (sig := sig) supply he env small deep chosen _ 0 0 d j' rfl
        tr.1 tr.2.1 r0 progress code
      exact ⟨n',p'.weaken fun z => ⟨⟨TrapResult.then tr z.1.1,z.1.2⟩,z.2⟩⟩
  exact ⟨_,plan⟩

end Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.File
