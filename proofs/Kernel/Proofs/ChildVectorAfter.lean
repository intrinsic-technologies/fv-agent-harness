import Kernel.Proofs.ChildVectorLoop
import Kernel.Proofs.ChildVectorStart

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.Child
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ChildVector
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i : Fin 16} {t ret : Addr} {u j : Nat} {a c : PlatformState}

theorem afterCopy (rows : Recording)
    (calls : Scalar rows) (data : ChildData.StoreData)
    (he : EnvValid c6iMetalLayout e) (env : Env i t (view a)) (small : (view a).regs[1].toNat ≤ 16)
    (deep : 0x1220070 ≤ t.toNat)
    (ready : HighCert.Ready w e c) (seg : Trap.Segments c)
    (cp : WCopied w i t ret (view a) (view c)) (kc : Direct.SysTransition.kernelCode c.cpu.CS)
    (kept : Retained a c) (tables : TablesAt i t a c)
    (path : Span e sig (rows.check w e sig i u a) u a j c) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (rows.check w e sig i u a) n j c
      (fun _ g => (Trail w e c g ∧ Exit w i t ret a g) ∧
        Direct.SysTransition.kernelCode g.cpu.CS) := by
  have lo := env.lo
  have hi := env.hi
  have stop {g : PlatformState} (res : Trail w e c g ∧ WAtExit w t ret (view a) (view g))
      (stable : Retained c g) : Trail w e c g ∧ Exit w i t ret a g :=
    ⟨res.1,res.2,fun _ _ _ p _ => (stable.count p).trans (kept.count p)⟩
  by_cases r : (view c).regs[0] = 0
  rotate_left
  · exact ⟨_,by decide,(ChildVector.stackPlan (u := u) (a := a) (i := i) (j := j)
      rows he ready seg kc (faultK cp.pc r)).weaken
      fun hh => ⟨stop (exitFromW env cp (fun _ q => q) hh.1) hh.2.2,hh.2.1⟩⟩
  by_cases n : (view c).regs[3] = 0
  · exact ⟨_,by decide,(ChildVector.stackPlan (u := u) (a := a) (i := i) (j := j)
      rows he ready seg kc (emptyK cp.pc r n)).weaken
      fun hh => ⟨stop (exitFromW env cp (fun _ q => q) hh.1) hh.2.2,hh.2.1⟩⟩
  obtain ⟨m,plan⟩ := RunGuardCold.Cost.bindVariable
    (S := fun _ g => (Trail w e c g ∧ Exit w i t ret a g) ∧
      Direct.SysTransition.kernelCode g.cpu.CS)
    (ChildVector.stackPlan (u := u) (a := a) (i := i) (sig := sig) (j := j)
      rows he ready seg kc (loopK cp.pc r n cp.bp)).history
    fun {j' d} hh => by
      obtain ⟨pre,_,res,code,stable⟩ := hh
      obtain ⟨tr,z,⟨zpc,z14,z13,z12,zkeep,zram⟩,pcz,regs,mem⟩ := TrapResult.split res
      rw [zram] at mem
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
      have r0 : WRound w i t ret (view a) 0 0 (view d) := by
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
      have head : AtHead i a t 0 0 d := by
        intro issue orig p _
        obtain ⟨entries,table,packed⟩ := tables issue orig r
        refine ⟨[],entries,ChildVector.Cursor.start table (packed.frame table.small env fr)
          ((stable.count p).trans (kept.count p)) ?_⟩
        exact orig.kept.trans ((kept.reads (SysTransition.writeBootFrame cp.kept) i).trans
          (stable.reads (mem.mono fun _ hp => Inputs.tables hp) i))
      obtain ⟨n',_,p'⟩ := loopPlan rows calls data he env small deep _ 0 0 d j' rfl
        tr.1 tr.2.1 r0 head (path.trans pre) code
      refine ⟨n',p'.weaken fun h' => ?_⟩
      exact ⟨⟨TrapResult.then tr h'.1.1,h'.1.2⟩,h'.2⟩
  exact ⟨_+m,by omega,plan⟩

end Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.Child
