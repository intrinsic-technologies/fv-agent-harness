import Kernel.Proofs.ProcessFilesOpenResult

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Harness.Proofs.ProcessWorkspace.OpenSupport
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Proofs.Direct
open Kernel.Proofs.Direct.SlotModel.FsRun
open Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr_bounds)
open Kernel.Proofs.Checked.Execution

variable {d f : Fin 32} {z u v : View} {i : Nat} {rs : ProcessRun.Regs}
  {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b c : PlatformState}
  {j t : Nat} {ip : Addr}

def Cell (d : Fin 32) := Window (Transport.fdAddr FsRun.lm 1 d).toNat 2

private theorem below {q : Addr} (hq : Cell d q) : q.toNat < 0x211d60 := by
  have bound := hq.2
  rw [fdNat] at bound
  change q.toNat < 0x20d210 + 912 * 1 + 776 + 4 * d.val + 2 at bound
  omega

private theorem channel (q : Addr) (hq : Cell d q) : ChanBytes q :=
  (chanFd 1 d).2.2 q hq.1 (by have := hq.2; omega)

private theorem allocation {r : Option Nat}
    (hi : i < 256) (small : ∀ k, r = some k → k < 128) (af : Open.Mode.After u i r v) :
    Frame (Cell d) u.ram v.ram := by
  refine frameOfWrites (af.frame hi) ?_
  intro q hq a h
  have low := below hq
  left
  simp only [Open.Mode.writes,List.cons_append,List.nil_append,List.mem_cons] at h
  rcases h with rfl | rfl | h
  · exact Nat.le_trans low (by decide)
  · exact Nat.le_trans low (by decide)
  cases r with
  | none => simp [Open.Ofile.changes] at h
  | some k =>
    have row := ofileNat (small k rfl)
    have inode := inodeAddr_bounds hi
    simp only [Open.Ofile.changes,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · dsimp only
      rw [row]
      omega
    · dsimp only
      omega

private theorem tail (hi : i < 256)
    (out : Open.Mode.Outcome rs u FsRun.poolWords i 1 f v)
    (other : v.regs[0].toNat ≠ d.val) : Frame (Cell d) u.ram v.ram := by
  cases out with
  | ok _ post =>
    obtain ⟨x,af,hk,y,ready,done⟩ := post
    have diff : f.val ≠ d.val := by
      rw [done.ax] at other
      have eq : (bump f.val).toNat = f.val := addr_nat (by omega)
      rw [eq] at other
      exact other
    have middle : Frame (Cell d) x.ram y.ram := by
      refine frameOfWrites ready.frame ?_
      exact fun _ hq a ha => .inl (Nat.le_trans (below hq)
        (Nat.le_trans (by decide) (Open.Route.range hi a ha).1))
    refine ((allocation hi (fun k eq => by cases eq; exact hk) af).trans middle).trans ?_
    rw [done.ram]
    refine frameOfWrites (Open.Publish.frame _ _ _ _ _) ?_
    intro q hq a ha
    obtain rfl := List.mem_singleton.mp ha
    unfold Cell Window at hq
    rw [fdNat] at hq
    dsimp only
    rw [FsRecovery.descriptor_nat]
    omega
  | full _ _ post =>
    obtain ⟨x,af,ret⟩ := post
    rw [ret.ram]
    exact allocation hi (fun _ eq => by cases eq) af
  | undo _ _ post =>
    obtain ⟨x,y,af,rollback,ret⟩ := post
    rw [ret.ram]
    refine (allocation hi (fun _ eq => by cases eq) af).trans (frameOfWrites (rollback.frame hi) ?_)
    exact fun _ hq a ha => .inl (Nat.le_trans (below hq)
      (Nat.le_trans (by decide) (Open.Rollback.range hi a ha).1))

private theorem body (ret : Signed.Returned rs 1 z v)
    (other : v.regs[0].toNat ≠ d.val) : Frame (Cell d) z.ram v.ram := by
  rcases ret with err | ⟨y,x,i,f,split,_,hi,_,origin,out⟩
  · exact err.ram.mono fun q hq => (chanResolve q (channel q hq)).2
  have start : Frame TailKeep z.ram x.ram := by
    rcases origin with ⟨_,found⟩ | created
    · rw [found.ram]
      exact splitFrame split
    obtain ⟨_,_,_,_,_,bound,_,low,_,cleared,names,ram⟩ := created.made
    rw [ram]
    exact madeFrame split bound low cleared names _
  exact (start.mono fun q hq => chanTail q (chanKeep q (channel q hq))).trans (tail hi out other)

theorem opened [Kernel.Proofs.NetworkConfig] (ans : ProcessFiles.OpenAt w e sig b j 1 ip t c)
    (other : c.cpu.GPR[0].toNat ≠ d.val) :
    Frame (Cell d) (traceWith e sig b j).cpu.external c.cpu.external := by
  obtain ⟨_,_,_,_,_,h,src,_,_,fresh,hd,mt,z,v,res,ret,vm⟩ := ans
  have first : Frame FsRun.TableBytes (traceWith e sig b j).cpu.external (view h).ram :=
    (src.frame.mono fun _ hp => FsRun.Records.input (FsRun.TableBytes.records hp)).trans
      ((RunGuardCold.Fresh.toEntry fresh hd mt).mono fun _ hp =>
        ⟨FsRun.Records.input (FsRun.TableBytes.records hp),
          SlotModel.FsRecovery.SysClose.tables_outside hp 1⟩)
  change (view c).regs[0].toNat ≠ d.val at other
  rw [vm.regs] at other
  exact (((first.mono fun q hq => (channel q hq).1).trans
    (res.frame.mono fun q hq => chanResolve q (channel q hq))).trans (body ret other)).trans
    (vm.mem.mono fun q hq => chanInputs q (channel q hq))

theorem denied [Kernel.Proofs.NetworkConfig] (ans : ProcessFiles.DeniedAt w e sig b j 1 ip t c) :
    Frame (Cell d) (traceWith e sig b j).cpu.external c.cpu.external := by
  obtain ⟨_,_,_,ent,_,_,_,_,_,⟨_,fresh,rej⟩,mt⟩ := ans
  intro q hq
  have inp := chanInputs q (channel q hq)
  have result := mt.mem q inp
  rw [rej.mem] at result
  exact result.trans ((fresh.afterPush.frame q
    (SlotModel.FsRecovery.SysClose.tables_outside (channel q hq).1 1)).trans (ent.frame q inp))

theorem cell {m n : Ram} (fr : Frame (Cell d) m n) :
    ramReadU16 n (Transport.fdAddr ProcessView.link 1 d) =
    ramReadU16 m (Transport.fdAddr ProcessView.link 1 d) := by
  have e := FsRecovery.descriptor_nat 1 d
  apply UInt16.toBitVec_inj.mp
  rw [← (FsRecovery.descriptor_reads n 1 d).1,← (FsRecovery.descriptor_reads m 1 d).1]
  exact fr.load (n := 16) ⟨by omega,by omega,fun _ lo hi => ⟨lo,hi⟩⟩

end Harness.Proofs.ProcessWorkspace.OpenSupport
