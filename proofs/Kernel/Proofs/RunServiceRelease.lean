import Kernel.Proofs.RunServiceHistory
import Kernel.Proofs.NetRunRxStores

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m}
  {h r : Nat} {c : RxCompletion} {live : List RxCompletion} {P : History}
  {d : Ena.Device} {data : ByteArray}

def Enabled (d : Ena.Device) := d.resetting = false ∧ d.ctrl.rss = true

def handled (cfg : Ena.Config) (d : Ena.Device) (m : Ram) : Kernel.Proofs.Checked.Ena.Step cfg m :=
  (barEvents cfg m).foldl handle (beginStep cfg d m)

structure Owned (P : History) (h : Nat) (live : List RxCompletion)
    (r : Nat) (s : Kernel.Proofs.Checked.Ena.Step cfg m) : Prop where
  ring : Ring P h live s.nic s.ram
  enabled : Enabled s.nic
  count : frontier s.nic = r

theorem advance_one (h : Nat) : advance (h+32) ((h+33)%65536) 256 = some 1 := by
  have small : (h+33)%65536 < 65536 := by omega
  have delta : ((h+33)%65536 + 65536 - (h+32)%65536)%65536 = 1 := by omega
  simp [advance,guard,small,delta]

def postedAgain (d : Ena.Device) (h n : Nat) (data : ByteArray) : Ena.Device :=
  {d with
    rx := some (queueState (h+1) n)
    ctrl := { d.ctrl with rxPool := d.ctrl.rxPool ++ [(h+32,data.data)] } }

theorem rotate {ys : List Nat} {v : Nat} (distinct : (v :: ys).Nodup) :
    (ys ++ [v]).Nodup := by
  have perm : ([v] ++ ys).Perm (ys ++ [v]) := List.perm_append_comm
  exact perm.nodup_iff.mp distinct

theorem Ring.release (inv : Ring P h (c :: live) d m) (wire : RxPost.Wire (h+32) c.id data) :
    Ring P (h+1) live (postedAgain d h live.length data) m := by
  have count : h + (c :: live).length = h+1 + live.length := by
    rw [List.length_cons]
    omega
  refine ⟨rfl,inv.wires.append wire.singleton,inv.canonical,?_,inv.ranks.rest,?_,?_,?_,count ▸ inv.empty⟩
  · have prev := inv.room
    rw [List.cons_append,List.length_cons] at prev
    exact Nat.le_of_succ_le prev
  · have id := wire.2.2.2.2.1
    have prev := inv.ids
    rw [List.cons_append,List.map_cons,List.cons_append] at prev
    have eq : poolIds (postedAgain d h live.length data) = poolIds d ++ [c.id] := by
      simp only [poolIds,postedAgain,List.map_append,List.map_cons,List.map_nil,poolId,id]
    rw [eq,← List.append_assoc]
    exact rotate prev
  · intro z hz
    exact inv.packets z (.tail _ hz)
  · intro z hz
    exact inv.entries z (.tail _ hz)

theorem Ring.pool_pending (inv : Ring P h live d m) :
    (poolIds d ++ (waiting d).map RxCompletion.id).Nodup := by
  have prev := inv.ids
  rw [List.map_append,List.append_assoc] at prev
  have enough : ((waiting d).map RxCompletion.id ++ poolIds d).Nodup := by
    generalize live.map RxCompletion.id = xs at prev
    induction xs with
    | nil => exact prev
    | cons x xs ih => exact ih (List.nodup_cons.mp prev).2
  exact List.perm_append_comm.nodup_iff.mp enough

theorem publish_one (pos : Nat)
    (rd : readBytes m (NetRun.rxEntry pos) 16 = some data) :
    (List.range' pos 1).mapM (fun p =>
      (readBytes m (ringEntry 0x1606000 256 16 p) 16).map (fun f => (p,f.data))) =
      some [(pos,data.data)] := by
  rw [show List.range' pos 1 = [pos] from rfl]
  have eq : readBytes m (ringEntry 0x1606000 256 16 pos) 16 = some data := rd
  simp [eq]

theorem Owned.repost (a : Owned P h (c :: live) r s) (dma : cfg.dma = Kernel.Spec.Layout.c6iMetalLayout.nicDma)
    (rd : readBytes s.ram (NetRun.rxEntry (h+32)) 16 = some data)
    (wire : RxPost.Wire (h+32) c.id data) :
    Owned P (h+1) live r (ioNotify s false ((h+33)%65536)) := by
  let q := queueState h (c :: live).length
  have eq : queue s.nic false = some q := a.ring.queue
  have depth : ¬ q.posted + 1 > q.head + q.depth := by
    simp only [q,queueState,List.length_cons]
    omega
  have valid : (!ringValid cfg 0x1606000 q.depth 16 || !ringShape cfg q.cqBase q.depth 16) = false := by
    change (!ringValid cfg 0x1606000 256 16 || !ringShape cfg 0x1605000 256 16) = false
    unfold ringShape ringValid Config.inDma Config.dmaEnd Config.dmaBase
    rw [dma]
    decide
  have again := a.ring.release wire
  have unique := again.pool_pending
  have fresh : ((s.nic.ctrl.rxPool ++ [(h+32,data.data)]).map
      (fun p => field ⟨p.2⟩ 4 2) ++
      (s.nic.ctrl.pendingRx.toList ++ s.nic.ctrl.rxBacklog).map RxCompletion.id).Nodup := unique
  have one : advance q.posted ((h+33)%65536) q.depth = some 1 := advance_one h
  have posted : (List.range' q.posted 1).mapM (fun p =>
      (readBytes s.ram (ringEntry 0x1606000 q.depth 16 p) 16).map (fun f => (p,f.data))) =
      some [(h+32,data.data)] := publish_one _ rd
  have next : {q with sqBase := some 0x1606000, posted := q.posted + 1} = queueState (h+1) live.length := by
    simp only [q,queueState,List.length_cons]
    rw [show h + (live.length + 1) = h+1 + live.length by omega,
      show h+32+1 = h+1+32 by omega]
  simp only [ioNotify,Id.run,pure,eq,one,show q.sqBase = some 0x1606000 from rfl,
    Option.isNone_some,Bool.false_eq_true,↓reduceIte,ite_eq_right depth,valid]
  rw [posted]
  simp only [fresh,not_true_eq_false,↓reduceIte,next]
  refine ⟨again,a.enabled,?_⟩
  change frontier (postedAgain s.nic h live.length data) = _
  rw [again.count,← a.count,a.ring.count,List.cons_append,List.length_cons]
  change h + 1 + (live ++ waiting s.nic).length = _
  omega

end Kernel.Proofs.Direct.RunService
