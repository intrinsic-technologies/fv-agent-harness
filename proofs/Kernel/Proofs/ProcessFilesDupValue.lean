import Kernel.Proofs.ProcessFilesDup
import Kernel.Proofs.ProcessFilesRows

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.FdPipe (FdTables openFile)
open Kernel.Proofs.KernelObjects.Ramfs (ofileAddr ofileAddr_bounds)
open SlotModel.FsRun.Dup2
open SlotModel.FsRun.Fcntl (lookupResult status)
open SlotModel.FsRecovery.Close (Survivors)
open ProcessView ProcessView.Files
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {x z : View} {i : Fin 16} {m n : Ram} {words : Nat}
  {o : Description} {u : Inode}

theorem earlyDup (e : Early x i) :
    earlyResult x i = -9 ∨
      earlyResult x i = x.regs[2] ∧ x.regs[6] = x.regs[2] := by
  unfold earlyResult
  by_cases h : lookupResult i x ≠ 0
  · rw [ite_eq_left h]
    left
    unfold lookupResult status at h ⊢
    split
    · rfl
    · rename_i lo
      rw [ite_eq_right lo] at h
      split
      · rename_i ok
        rw [ite_eq_left ok] at h
        exact (h rfl).elim
      · rfl
  rw [ite_eq_right h]
  by_cases big : 31 < x.regs[2].toNat
  · rw [ite_eq_left big]; exact .inl rfl
  rw [ite_eq_right big]
  exact .inr ⟨rfl,(e.resolve_left h).resolve_left big⟩

theorem dupAlias {tables : FdTables x.ram} {f : Fin 32}
    (src : f.val = x.regs[6].toNat)
    (post : Dup2Post x i 0x200cae words tables z) :
    z.regs[0] = -9 ∨ z.regs[0] = x.regs[2] ∧ ∃ d : Fin 32, d.val = x.regs[2].toNat ∧
      ramReadU16 z.ram (Transport.fdAddr link i d) = ramReadU16 x.ram (Transport.fdAddr link i f) := by
  rcases post with ⟨e,back⟩ | ⟨y,b,e,_,_,_,ax,_,ram⟩ |
    ⟨y,_,small,b,e,_,_,ax,_,mid,_,ram⟩
  · rw [back.result,back.ram]
    rcases earlyDup e with bad | ⟨ok,same⟩
    · exact .inl bad
    exact .inr ⟨ok,f,src.trans (congrArg BitVec.toNat same),rfl⟩
  · obtain ⟨lo,small,_⟩ := notEarly e
    have eq : f = SlotModel.FsRun.Fcntl.index x.regs[6] lo := Fin.ext src
    rw [eq,ram,emptyRam]
    exact .inr ⟨ax,_,rfl,(put_alias _ b lo small).number⟩
  obtain ⟨lo,_,_⟩ := notEarly e
  have eq : f = SlotModel.FsRun.Fcntl.index x.regs[6] lo := Fin.ext src
  rw [eq,ram]
  exact .inr ⟨ax,_,rfl,(put_alias mid b lo small).number⟩

theorem surviving_fields (h : Survivors m n)
    (live : ramReadU32 n (Transport.openFileAddr link o.val) ≠ 0) :
    let a := Transport.openFileAddr link o.val
    ramReadU32 n (a + 4) = ramReadU32 m (a + 4) ∧
    ramReadU32 n (a + 8) = ramReadU32 m (a + 8) := by
  have refs : (openFile n o).refs ≠ 0 := by
    rw [FsRecovery.file_refs]
    exact fun zero => live (UInt32.toNat_inj.mp zero)
  obtain ⟨_,kind,obj⟩ := h o refs
  have bound := ofileAddr_bounds o.isLt
  have a4 : (ofileAddr o.val + 4).toNat = (ofileAddr o.val).toNat + 4 := addr_sum _ 4 (by omega)
  have a8 : (ofileAddr o.val + 8).toNat = (ofileAddr o.val).toNat + 8 := addr_sum _ 8 (by omega)
  rw [FsRun.file_read,FsRun.file_read] at kind obj
  change (memLoad n (ofileAddr o.val + 4) 32).toNat = (memLoad m (ofileAddr o.val + 4) 32).toNat at kind
  change (memLoad n (ofileAddr o.val + 8) 32).toNat = (memLoad m (ofileAddr o.val + 8) 32).toNat at obj
  rw [PrepMap.load32 _ (by omega),PrepMap.load32 _ (by omega)] at kind
  rw [PrepMap.load32 _ (by omega),PrepMap.load32 _ (by omega)] at obj
  exact ⟨UInt32.toNat_inj.mp kind,UInt32.toNat_inj.mp obj⟩

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {j t : Nat} {ip : Addr}

variable [Kernel.Proofs.NetworkConfig]

theorem DupAt.enter (src : SlotModel.SysTransition.AtDispatchEntry w e sig b j i ip t c)
    {a : PlatformState} {y : View}
    (fresh : SlotModel.SysTransition.Fresh i (view c) y)
    (hd : SlotModel.SysTransition.Handler y 28 0x200cae x) (mt : Matches x (view a)) :
    Frame FsRun.TableBytes (traceWith e sig b j).cpu.external a.cpu.external := by
  apply (src.frame.mono (fun _ hp => FsRun.Records.input (FsRun.TableBytes.records hp))).trans
  exact (toDup2Entry fresh hd mt).mono fun _ hp =>
    ⟨FsRun.Records.input (FsRun.TableBytes.records hp),SlotModel.FsRecovery.SysClose.tables_outside hp i⟩

theorem DupAt.value (ans : DupAt w e sig b j i ip t c)
    (held : File (traceWith e sig b j) i (traceWith e sig b j).cpu.GPR[7].toNat o u) :
    c.cpu.GPR[0] = -9 ∨ c.cpu.GPR[0] = (traceWith e sig b j).cpu.GPR[6] ∧
      File c i (traceWith e sig b j).cpu.GPR[6].toNat o u := by
  obtain ⟨_,a,_,src,_,h,x,y,_,_,_,fresh,hd,mt,_,_,_,_,_,_,_,v,post,ex,_,vm⟩ := ans
  have source := file_frame (DupAt.enter src fresh hd mt) held
  obtain ⟨⟨f,eq,idx,_⟩,kind,obj⟩ := source
  have old : (view h).regs[6] = (traceWith e sig b j).cpu.GPR[7] := by
    rw [mt.regs]
    exact (hd.args 0).2.1.trans (fresh.user _ src.origin.regs).2.1
  have new : (view h).regs[2] = (traceWith e sig b j).cpu.GPR[6] := by
    rw [mt.regs]
    exact (hd.args 0).2.2.1.trans (fresh.user _ src.origin.regs).2.2.1
  have ax : c.cpu.GPR[0] = v.regs[0] := by change (view c).regs[0] = _; rw [vm.regs]
  rcases dupAlias (f := f) (by rw [old]; exact eq) post with bad | ⟨ok,d,dst,alias⟩
  · exact .inl (ax.trans bad)
  refine .inr ⟨ax.trans (ok.trans new),?_⟩
  have slot : (ramReadU16 v.ram (Transport.fdAddr link i d)).toNat = o.val+1 :=
    (congrArg UInt16.toNat alias).trans idx
  have live := ex.runtime.balanced.holds i d o slot
  have sv : Survivors (view h).ram v.ram := by
    rcases ex.chan with kept | ⟨_,_,kept,_⟩ <;> exact kept.files
  obtain ⟨k,p⟩ := surviving_fields (o := o) sv live
  have tables : Frame FsRun.TableBytes v.ram c.cpu.external :=
    vm.mem.mono fun _ hp => FsRun.Records.input (FsRun.TableBytes.records hp)
  have file := FsRun.TableBytes.file o
  have r := LoaderSpan.word32 tables (Transport.openFileAddr link o.val) (fun j h => file.byte j (by omega))
  have addr := tables.load (n := 16) ((FsRun.TableBytes.fd i d).sub 0 2 (by decide))
  rw [BitVec.add_zero,(FsRecovery.descriptor_reads _ _ _).1,
      (FsRecovery.descriptor_reads _ _ _).1] at addr
  refine ⟨⟨d,dst.trans (congrArg BitVec.toNat new),(congrArg BitVec.toNat addr).trans slot,
    fun zero => live (r.symm.trans zero)⟩,?_,?_⟩
  · have eq : ramReadU32 c.cpu.external (Transport.openFileAddr link o.val + 4) =
        ramReadU32 (view h).ram (Transport.openFileAddr link o.val + 4) :=
      (LoaderSpan.word32 tables _ ((file.sub 4 4 (by decide)).byte)).trans k
    rw [eq]; exact kind
  · have eq := LoaderSpan.word32 tables _ ((file.sub 8 4 (by decide)).byte)
    exact (congrArg UInt32.toNat (eq.trans p)).trans obj

end Kernel.Proofs.Direct.ProcessFiles
