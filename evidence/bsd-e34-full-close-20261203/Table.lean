import TableShard00
import TableShard01
import TableShard02
import TableShard03
import TableShard04
import TableShard05
import TableShard06
import TableShard07
import TableShard08
import TableShard09
import TableShard10
import TableShard11
import TableShard12
import TableShard13
import TableShard14
import TableShard15
import TableShard16
import TableShard17
import TableShard18
import TableShard19
import TableShard20
import TableShard21
import TableShard22
import TableShard23
import TableShard24
import TableShard25
import TableShard26
import TableShard27
import TableShard28
import TableShard29
namespace E34Cert
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
theorem table_correct : ∀ k : Fin 300, fast (k.val+1) = tab k.val := by
  intro k
  have hk := k.isLt
  by_cases h0 : k.val < 10
  · have h := shard00 ⟨k.val-0,by omega⟩
    have he : k.val - 0 + 0 = k.val := by omega
    simpa only [he] using h
  by_cases h1 : k.val < 20
  · have h := shard01 ⟨k.val-10,by omega⟩
    have he : k.val - 10 + 10 = k.val := by omega
    simpa only [he] using h
  by_cases h2 : k.val < 30
  · have h := shard02 ⟨k.val-20,by omega⟩
    have he : k.val - 20 + 20 = k.val := by omega
    simpa only [he] using h
  by_cases h3 : k.val < 40
  · have h := shard03 ⟨k.val-30,by omega⟩
    have he : k.val - 30 + 30 = k.val := by omega
    simpa only [he] using h
  by_cases h4 : k.val < 50
  · have h := shard04 ⟨k.val-40,by omega⟩
    have he : k.val - 40 + 40 = k.val := by omega
    simpa only [he] using h
  by_cases h5 : k.val < 60
  · have h := shard05 ⟨k.val-50,by omega⟩
    have he : k.val - 50 + 50 = k.val := by omega
    simpa only [he] using h
  by_cases h6 : k.val < 70
  · have h := shard06 ⟨k.val-60,by omega⟩
    have he : k.val - 60 + 60 = k.val := by omega
    simpa only [he] using h
  by_cases h7 : k.val < 80
  · have h := shard07 ⟨k.val-70,by omega⟩
    have he : k.val - 70 + 70 = k.val := by omega
    simpa only [he] using h
  by_cases h8 : k.val < 90
  · have h := shard08 ⟨k.val-80,by omega⟩
    have he : k.val - 80 + 80 = k.val := by omega
    simpa only [he] using h
  by_cases h9 : k.val < 100
  · have h := shard09 ⟨k.val-90,by omega⟩
    have he : k.val - 90 + 90 = k.val := by omega
    simpa only [he] using h
  by_cases h10 : k.val < 110
  · have h := shard10 ⟨k.val-100,by omega⟩
    have he : k.val - 100 + 100 = k.val := by omega
    simpa only [he] using h
  by_cases h11 : k.val < 120
  · have h := shard11 ⟨k.val-110,by omega⟩
    have he : k.val - 110 + 110 = k.val := by omega
    simpa only [he] using h
  by_cases h12 : k.val < 130
  · have h := shard12 ⟨k.val-120,by omega⟩
    have he : k.val - 120 + 120 = k.val := by omega
    simpa only [he] using h
  by_cases h13 : k.val < 140
  · have h := shard13 ⟨k.val-130,by omega⟩
    have he : k.val - 130 + 130 = k.val := by omega
    simpa only [he] using h
  by_cases h14 : k.val < 150
  · have h := shard14 ⟨k.val-140,by omega⟩
    have he : k.val - 140 + 140 = k.val := by omega
    simpa only [he] using h
  by_cases h15 : k.val < 160
  · have h := shard15 ⟨k.val-150,by omega⟩
    have he : k.val - 150 + 150 = k.val := by omega
    simpa only [he] using h
  by_cases h16 : k.val < 170
  · have h := shard16 ⟨k.val-160,by omega⟩
    have he : k.val - 160 + 160 = k.val := by omega
    simpa only [he] using h
  by_cases h17 : k.val < 180
  · have h := shard17 ⟨k.val-170,by omega⟩
    have he : k.val - 170 + 170 = k.val := by omega
    simpa only [he] using h
  by_cases h18 : k.val < 190
  · have h := shard18 ⟨k.val-180,by omega⟩
    have he : k.val - 180 + 180 = k.val := by omega
    simpa only [he] using h
  by_cases h19 : k.val < 200
  · have h := shard19 ⟨k.val-190,by omega⟩
    have he : k.val - 190 + 190 = k.val := by omega
    simpa only [he] using h
  by_cases h20 : k.val < 210
  · have h := shard20 ⟨k.val-200,by omega⟩
    have he : k.val - 200 + 200 = k.val := by omega
    simpa only [he] using h
  by_cases h21 : k.val < 220
  · have h := shard21 ⟨k.val-210,by omega⟩
    have he : k.val - 210 + 210 = k.val := by omega
    simpa only [he] using h
  by_cases h22 : k.val < 230
  · have h := shard22 ⟨k.val-220,by omega⟩
    have he : k.val - 220 + 220 = k.val := by omega
    simpa only [he] using h
  by_cases h23 : k.val < 240
  · have h := shard23 ⟨k.val-230,by omega⟩
    have he : k.val - 230 + 230 = k.val := by omega
    simpa only [he] using h
  by_cases h24 : k.val < 250
  · have h := shard24 ⟨k.val-240,by omega⟩
    have he : k.val - 240 + 240 = k.val := by omega
    simpa only [he] using h
  by_cases h25 : k.val < 260
  · have h := shard25 ⟨k.val-250,by omega⟩
    have he : k.val - 250 + 250 = k.val := by omega
    simpa only [he] using h
  by_cases h26 : k.val < 270
  · have h := shard26 ⟨k.val-260,by omega⟩
    have he : k.val - 260 + 260 = k.val := by omega
    simpa only [he] using h
  by_cases h27 : k.val < 280
  · have h := shard27 ⟨k.val-270,by omega⟩
    have he : k.val - 270 + 270 = k.val := by omega
    simpa only [he] using h
  by_cases h28 : k.val < 290
  · have h := shard28 ⟨k.val-280,by omega⟩
    have he : k.val - 280 + 280 = k.val := by omega
    simpa only [he] using h
  have h := shard29 ⟨k.val-290,by omega⟩
  have he : k.val - 290 + 290 = k.val := by omega
  simpa only [he] using h
theorem actual_table (k : ℕ) (hk : k < 300) : E34Moment.a k = (tab k : ℝ) := by
  unfold E34Moment.a
  rw [fast_correct _ (by omega),table_correct ⟨k,hk⟩]
#print axioms table_correct
#print axioms actual_table
end E34Cert
